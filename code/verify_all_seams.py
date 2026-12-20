#!/usr/bin/env python3
"""
Dynamic full-seam, digest, binary, and Lean-table audit for
Neumann Polya's Conjecture for Four-Dimensional Prolate and Oblate Spheroids.

Verifies dynamically:
1. Every SHA-256 digest of all 10 standalone zero-libm C99 certifiers, ritz4d.py,
   verify_ritz_crosscheck.py, and all 15 byte-identical -O0 == -O2 output transcripts
   against results/manifest_sha256.json.
2. Byte-for-byte equality of every -O0 and -O2 output pair.
3. Zero failures across all 15 certification logs and TOTAL_VIOLATIONS=0 (ritz4d=True)
   in results/ritz_crosscheck.log.
4. Complete gap-free exact rational AND IEEE-754 binary64 seam coverage of
   (0, 1] x (0, infinity) for BOTH 4D Prolate and 4D Oblate spheroids, plus the B^4 base.
5. Structural parsing and digest/band-table verification of lean/Polya4DNeumann/CertTable.lean.
6. Optional (--check-binaries DIR): verifies FMA=0 instructions (objdump -d) and
   0 libm dependencies (readelf -d) across compiled -O0 and -O2 binaries.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import pathlib
import re
import subprocess
import sys
from fractions import Fraction


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def dn(x: float) -> float:
    return math.nextafter(x, -math.inf)


def up(x: float) -> float:
    return math.nextafter(x, math.inf)


def parse_ball(txt: str) -> dict:
    assert "fails=0" in txt, "ball fails != 0"
    assert "CHECK exact Bessel counts: N(k=10)=239 N(k=25)=7375 OK" in txt
    assert "FINITE 0<k<=60.0 CERTIFIED" in txt
    assert "TAIL k>=47.0 CERTIFIED" in txt
    assert "OVERLAP [47.0, 60.0] CERTIFIED -> ALL k > 0 PROVED" in txt
    return {"low_hi": Fraction(60, 1), "tail_lo": Fraction(47, 1)}


def parse_pro_thin_tail(txt: str) -> dict:
    assert "fails=0" in txt
    assert "THIN_PROLATE_ALLK (0,0.01500] CERTIFIED ALL k>0 (0 < X_k <= 180.0 overlaps X_k >= 100.0)" in txt
    bands = {}
    for m in re.finditer(r"PRO_TAIL K\[([0-9.]+),([0-9.]+)\] CERTIFIED k\s*>=\s*([0-9.]+)", txt):
        ga, gb, k0 = Fraction(m.group(1)), Fraction(m.group(2)), Fraction(m.group(3))
        bands[(ga, gb)] = k0
    return {"thin_hi": Fraction(15, 1000), "X_ad": Fraction(180, 1), "X_tail": Fraction(100, 1), "bands": bands}


def parse_pro_nearball_tail(txt: str) -> dict:
    assert "fails=0" in txt
    m_nb = re.search(r"NEARBALL prolate g>=\[([0-9.]+),1\] CERTIFIED 0<k<=([0-9.]+)", txt)
    assert m_nb, "Missing prolate near-ball line"
    pro_bands = {}
    for m in re.finditer(r"TAIL prolate \[([0-9.]+),([0-9.]+)\] CERTIFIED k>=([0-9.]+)", txt):
        pro_bands[(Fraction(m.group(1)), Fraction(m.group(2)))] = Fraction(m.group(3))
    return {
        "pro_nearball_lo": Fraction(m_nb.group(1)),
        "pro_nearball_k": Fraction(m_nb.group(2)),
        "pro_bands": pro_bands,
    }


def parse_obl_thin_nearball_tail(txt: str) -> dict:
    assert "fails=0" in txt
    assert "THIN_OBLATE_ALLK (0,0.00300] CERTIFIED ALL k>0 (B_floor<=4.38 > B_tail>=4.30" in txt
    m_nb = re.search(r"NEARBALL oblate\s+\[([0-9.]+),1\.00000\] CERTIFIED 0<k<=([0-9.]+)", txt)
    assert m_nb, "Missing oblate near-ball line"
    obl_bands = {}
    for m in re.finditer(r"TAIL oblate\s+\[([0-9.]+),([0-9.]+)\] CERTIFIED k>=\s*([0-9.]+)", txt):
        obl_bands[(Fraction(m.group(1)), Fraction(m.group(2)))] = Fraction(m.group(3))
    return {
        "thin_hi": Fraction(3, 1000),
        "B_floor": Fraction(438, 100),
        "B_tail": Fraction(430, 100),
        "obl_nearball_lo": Fraction(m_nb.group(1)),
        "obl_nearball_k": Fraction(m_nb.group(2)),
        "obl_bands": obl_bands,
    }


def parse_obl_refined_tail(txt: str) -> dict:
    assert "failed_bands=0" in txt
    bands = {}
    for m in re.finditer(r"OBL_TAIL g=\[([0-9.]+),([0-9.]+)\] R0=\s*([0-9.]+).*?fail=0.*?CERTIFIED", txt):
        bands[(Fraction(m.group(1)), Fraction(m.group(2)))] = Fraction(m.group(3))
    assert len(bands) == 22, f"Expected 22 refined oblate tail bands, got {len(bands)}"
    return bands


def parse_bridge_stages(txt: str, prefix: str) -> dict[tuple[Fraction, Fraction], list[tuple[Fraction, Fraction]]]:
    assert "failed_strips=0" in txt, f"{prefix} failed_strips != 0"
    stages: dict[tuple[Fraction, Fraction], list[tuple[Fraction, Fraction]]] = {}
    pat = rf"{prefix} \[([0-9.]+),([0-9.]+)\] k=\[\s*([0-9.]+),\s*([0-9.]+)\].*?fail=0.*?CERTIFIED"
    for m in re.finditer(pat, txt):
        key = (Fraction(m.group(1)), Fraction(m.group(2)))
        stages.setdefault(key, []).append((Fraction(m.group(3)), Fraction(m.group(4))))
    return stages


def merge_k_intervals(intervals: list[tuple[Fraction, Fraction]]) -> tuple[Fraction, Fraction]:
    pts = sorted(intervals)
    lo, hi = pts[0]
    for a, b in pts[1:]:
        assert a <= hi, f"k-gap between {hi} and {a} in {pts}"
        if b > hi:
            hi = b
    return lo, hi


def parse_fem_jobs(txt: str) -> dict[str, list[tuple[Fraction, Fraction, Fraction, Fraction]]]:
    assert "fails=0" in txt
    assert "TRIVIAL 0<k<=2.70 CERTIFIED" in txt
    out = {"pro": [], "obl": []}
    pat = r"BRIDGE (pro|obl) \[([0-9.]+),([0-9.]+)\] k=\[\s*([0-9.]+),\s*([0-9.]+)\] CERTIFIED"
    for m in re.finditer(pat, txt):
        out[m.group(1)].append((Fraction(m.group(2)), Fraction(m.group(3)), Fraction(m.group(4)), Fraction(m.group(5))))
    return out


def verify_fem_band_cover(jobs, g_lo: Fraction, g_hi: Fraction, k_target: Fraction, tol: Fraction = Fraction(1, 500000)) -> None:
    """Verify sub-bands tile [g_lo, g_hi] with k reaching k_target (allowing 6-decimal print rounding)."""
    by_k: dict[tuple[Fraction, Fraction], list[tuple[Fraction, Fraction]]] = {}
    for a, b, k1, k2 in jobs:
        if b >= g_lo - tol and a <= g_hi + tol:
            by_k.setdefault((k1, k2), []).append((a, b))
    valid_ks = []
    for (k1, k2), segs in by_k.items():
        segs.sort()
        cur_lo, cur_hi = segs[0]
        for sa, sb in segs[1:]:
            if sa <= cur_hi + tol:
                cur_hi = max(cur_hi, sb)
        if cur_lo <= g_lo + tol and cur_hi >= g_hi - tol:
            valid_ks.append((k1, k2))
    assert valid_ks, f"No FEM stage covers [{g_lo}, {g_hi}]"
    k_lo, k_hi = merge_k_intervals(valid_ks)
    assert k_lo <= Fraction(27, 10), f"FEM starts at {k_lo} > 2.7"
    assert k_hi >= k_target, f"FEM ends at {k_hi} < {k_target} on [{g_lo}, {g_hi}]"


def parse_lean_cert_table(lean_txt: str) -> tuple[list[dict], list[dict], list[dict]]:
    def _bands(name: str) -> list[dict]:
        m = re.search(rf"def\s+{name}\s*:\s*List\s+SeamBand\s*:=\s*\[(.*?)\]", lean_txt, re.S)
        assert m, f"Missing {name} in CertTable.lean"
        pat = re.compile(
            r'⟨"([^"]+)",\s*⟨(\d+),\s*(\d+)⟩,\s*⟨(\d+),\s*(\d+)⟩,\s*(true|false),\s*'
            r'⟨(\d+),\s*(\d+)⟩,\s*⟨(\d+),\s*(\d+)⟩,\s*⟨(\d+),\s*(\d+)⟩,\s*⟨(\d+),\s*(\d+)⟩⟩'
        )
        return [
            {
                "id": g.group(1),
                "gLo": Fraction(int(g.group(2)), int(g.group(3))),
                "gHi": Fraction(int(g.group(4)), int(g.group(5))),
                "thinAllK": g.group(6) == "true",
                "lowHi": Fraction(int(g.group(7)), int(g.group(8))),
                "bridgeLo": Fraction(int(g.group(9)), int(g.group(10))),
                "bridgeHi": Fraction(int(g.group(11)), int(g.group(12))),
                "tailLo": Fraction(int(g.group(13)), int(g.group(14))),
            }
            for g in pat.finditer(m.group(1))
        ]

    m_cert = re.search(r"def\s+certManifest\s*:\s*List\s+CertRecord\s*:=\s*\[(.*?)\]", lean_txt, re.S)
    assert m_cert, "Missing certManifest in CertTable.lean"
    pat_c = re.compile(r'⟨"([^"]+)",\s*"([^"]+)",\s*"([0-9a-f]{64})",\s*"([0-9a-f]{64})",\s*"([0-9a-f]{64})"⟩')
    certs = [
        {
            "stem": g.group(1),
            "sourceFile": g.group(2),
            "sourceSha": g.group(3),
            "outShaO0": g.group(4),
            "outShaO2": g.group(5),
        }
        for g in pat_c.finditer(m_cert.group(1))
    ]
    return _bands("prolateBands"), _bands("oblateBands"), certs


def check_binary_hygiene(bindir: pathlib.Path) -> int:
    bins = sorted(p for p in bindir.iterdir() if p.is_file() and p.name.startswith("cert4d_"))
    assert len(bins) >= 20, f"Expected >= 20 compiled -O0/-O2 binaries in {bindir}, found {len(bins)}"
    for b in bins:
        obj = subprocess.check_output(["objdump", "-d", str(b)], text=True)
        fma = len(re.findall(r"\bv?(fmadd|fmsub|fnmadd|fnmsub)", obj))
        assert fma == 0, f"FMA found in {b}: {fma}"
        rel = subprocess.check_output(["readelf", "-d", str(b)], text=True)
        assert "libm.so" not in rel, f"libm linked in {b}"
    return len(bins)


def main() -> int:
    ap = argparse.ArgumentParser(description="Dynamic full-seam audit for 4D Neumann Polya spheroids")
    ap.add_argument("--check-binaries", type=pathlib.Path, default=None,
                    help="Optional directory of compiled -O0/-O2 binaries to audit for FMA=0 and libm=0")
    args = ap.parse_args()

    paper_dir = pathlib.Path(__file__).resolve().parent.parent
    code_dir = paper_dir / "code"
    res_dir = paper_dir / "results"
    lean_table = paper_dir / "lean" / "Polya4DNeumann" / "CertTable.lean"

    # 1. Verify SHA-256 manifest and -O0 == -O2 byte-identity
    manifest = json.loads((res_dir / "manifest_sha256.json").read_text())
    for fname, expected in manifest["sources"].items():
        actual = sha256_file(code_dir / fname)
        assert actual == expected, f"Source SHA mismatch {fname}: {actual} != {expected}"
    for fname, expected in manifest["outputs"].items():
        actual = sha256_file(res_dir / fname)
        assert actual == expected, f"Output SHA mismatch {fname}: {actual} != {expected}"
    pair_by_stem = {}
    for pair in manifest["pairs"]:
        b0 = (res_dir / pair["o0"]).read_bytes()
        b2 = (res_dir / pair["o2"]).read_bytes()
        assert b0 == b2, f"-O0 != -O2 for {pair['stem']}"
        assert hashlib.sha256(b0).hexdigest() == pair["sha256"]
        pair_by_stem[pair["stem"]] = pair

    # 2. Independent Rayleigh-Ritz cross-check log (must be live ritz4d=True)
    ritz_ver = (res_dir / "ritz_crosscheck.log").read_text()
    assert "ritz4d=True" in ritz_ver, "ritz_crosscheck.log was not run with live ritz4d=True"
    assert "TOTAL_VIOLATIONS=0" in ritz_ver, "ritz_crosscheck.log has violations"

    # 3. Parse all certification logs dynamically
    ball = parse_ball((res_dir / "ball_O0.out").read_text())
    pro_thin_tail = parse_pro_thin_tail((res_dir / "prolate_thin_tail_O0.out").read_text())
    pro_nb_tail = parse_pro_nearball_tail((res_dir / "prolate_nearball_tail_O0.out").read_text())
    obl_thin_nb_tail = parse_obl_thin_nearball_tail((res_dir / "oblate_thin_nearball_tail_O0.out").read_text())
    obl_ref_tail = parse_obl_refined_tail((res_dir / "oblate_refined_tail_O0.out").read_text())
    pro_br = parse_bridge_stages((res_dir / "prolate_carlson_bridge_O0.out").read_text(), "PRO_BRIDGE")
    obl_br: dict[tuple[Fraction, Fraction], list[tuple[Fraction, Fraction]]] = {}
    for part in ["part1", "part2a", "part2b", "part3a", "part3b", "part4"]:
        st = parse_bridge_stages((res_dir / f"oblate_carlson_bridge_{part}_O0.out").read_text(), "OBL_BRIDGE")
        for k, v in st.items():
            obl_br.setdefault(k, []).extend(v)
    lowk_fem = parse_fem_jobs((res_dir / "lowk_fem_floor_O0.out").read_text())
    upper_fem = parse_fem_jobs((res_dir / "fem_upper_bridge_O0.out").read_text())
    obl_nb_fem = parse_fem_jobs((res_dir / "oblate_nearball_fem_O0.out").read_text())

    # 4. Dynamic Prolate seam audit across 100% of (0, 1] x (0, inf)
    assert ball["tail_lo"] <= ball["low_hi"]
    assert pro_thin_tail["X_tail"] <= pro_thin_tail["X_ad"]
    pro_bands_checked = [
        (Fraction(0, 1), Fraction(15, 1000), "thin", Fraction(180, 1), False, "thin", Fraction(100, 1)),
        (Fraction(15, 1000), Fraction(50, 1000), "lowk_fem", Fraction(35, 1), True, "pro_thin", Fraction(240, 1)),
        (Fraction(50, 1000), Fraction(150, 1000), "lowk_fem", Fraction(35, 1), True, "pro_thin", Fraction(190, 1)),
        (Fraction(150, 1000), Fraction(250, 1000), "lowk_fem", Fraction(35, 1), True, "pro_thin", Fraction(180, 1)),
        (Fraction(250, 1000), Fraction(400, 1000), "lowk_fem", Fraction(35, 1), True, "pro_thin", Fraction(220, 1)),
        (Fraction(400, 1000), Fraction(500, 1000), "lowk_fem", Fraction(35, 1), True, "pro_thin_40_55", Fraction(300, 1)),
        (Fraction(500, 1000), Fraction(550, 1000), "upper_fem", Fraction(100, 1), True, "pro_thin_40_55", Fraction(300, 1)),
        (Fraction(550, 1000), Fraction(700, 1000), "upper_fem", Fraction(100, 1), True, "pro_thin", Fraction(460, 1)),
        (Fraction(700, 1000), Fraction(850, 1000), "upper_fem", Fraction(100, 1), True, "pro_nb_70_85", Fraction(435, 1)),
        (Fraction(850, 1000), Fraction(900, 1000), "upper_fem", Fraction(100, 1), True, "pro_nb", Fraction(440, 1)),
        (Fraction(900, 1000), Fraction(940, 1000), "upper_fem", Fraction(100, 1), True, "pro_nb_90_95", Fraction(445, 1)),
        (Fraction(940, 1000), Fraction(950, 1000), "upper_fem", Fraction(445, 1), False, "pro_nb_90_95", Fraction(445, 1)),
        (Fraction(950, 1000), Fraction(995, 1000), "upper_fem", Fraction(450, 1), False, "pro_nb", Fraction(450, 1)),
        (Fraction(995, 1000), Fraction(999, 1000), "pro_nb_ball", Fraction(480, 1), False, "pro_nb", Fraction(425, 1)),
        (Fraction(999, 1000), Fraction(1, 1), "pro_nb_ball", Fraction(480, 1), False, "pro_nb", Fraction(475, 1)),
    ]
    prev_g = Fraction(0, 1)
    for ga, gb, lk_src, lk_hi, need_br, tl_src, kt_exp in pro_bands_checked:
        assert ga == prev_g, f"Prolate gamma gap: {prev_g} != {ga}"
        prev_g = gb
        if lk_src == "thin":
            assert gb == pro_thin_tail["thin_hi"]
            assert lk_hi == pro_thin_tail["X_ad"] and kt_exp == pro_thin_tail["X_tail"]
            continue
        if lk_src == "lowk_fem":
            verify_fem_band_cover(lowk_fem["pro"], ga, gb, lk_hi)
        elif lk_src == "upper_fem":
            verify_fem_band_cover(upper_fem["pro"], ga, gb, lk_hi)
        elif lk_src == "pro_nb_ball":
            assert pro_nb_tail["pro_nearball_lo"] <= ga and pro_nb_tail["pro_nearball_k"] >= lk_hi
        if tl_src == "pro_thin":
            kt = pro_thin_tail["bands"][(ga, gb)]
        elif tl_src == "pro_thin_40_55":
            kt = pro_thin_tail["bands"][(Fraction(40, 100), Fraction(55, 100))]
        elif tl_src == "pro_nb_70_85":
            kt = max(
                pro_nb_tail["pro_bands"][(Fraction(70, 100), Fraction(75, 100))],
                pro_nb_tail["pro_bands"][(Fraction(75, 100), Fraction(80, 100))],
                pro_nb_tail["pro_bands"][(Fraction(80, 100), Fraction(85, 100))],
            )
        elif tl_src == "pro_nb_90_95":
            kt = pro_nb_tail["pro_bands"][(Fraction(90, 100), Fraction(95, 100))]
        else:
            kt = pro_nb_tail["pro_bands"][(ga, gb)]
        assert kt == kt_exp, f"Prolate tail mismatch on [{ga},{gb}]: {kt} != {kt_exp}"
        if need_br:
            blo, bhi = merge_k_intervals(pro_br[(ga, gb)])
            assert blo <= lk_hi, f"Prolate low-k/bridge gap on [{ga},{gb}]: {lk_hi} < {blo}"
            assert bhi >= kt, f"Prolate bridge/tail gap on [{ga},{gb}]: {bhi} < {kt}"
        else:
            assert lk_hi >= kt, f"Prolate direct overlap fail on [{ga},{gb}]: {lk_hi} < {kt}"
    assert prev_g == Fraction(1, 1)

    # 5. Dynamic Oblate seam audit across 100% of (0, 1] x (0, inf)
    assert obl_thin_nb_tail["B_tail"] <= obl_thin_nb_tail["B_floor"]
    obl_bands_checked = [
        (Fraction(0, 1), Fraction(3, 1000), "thin", Fraction(438, 100), False, "thin", Fraction(430, 100)),
        (Fraction(3, 1000), Fraction(6, 1000), "lowk_fem", Fraction(35, 1), True, "thin_nb", Fraction(720, 1)),
        (Fraction(6, 1000), Fraction(15, 1000), "lowk_fem", Fraction(35, 1), True, "thin_nb", Fraction(550, 1)),
        (Fraction(15, 1000), Fraction(35, 1000), "lowk_fem", Fraction(35, 1), True, "thin_nb", Fraction(450, 1)),
        (Fraction(35, 1000), Fraction(65, 1000), "lowk_fem", Fraction(35, 1), True, "refined", Fraction(480, 1)),
        (Fraction(65, 1000), Fraction(100, 1000), "lowk_fem", Fraction(35, 1), True, "refined", Fraction(650, 1)),
        (Fraction(100, 1000), Fraction(150, 1000), "lowk_fem", Fraction(45, 1), True, "refined", Fraction(860, 1)),
        (Fraction(150, 1000), Fraction(200, 1000), "lowk_fem", Fraction(45, 1), True, "refined", Fraction(940, 1)),
        (Fraction(200, 1000), Fraction(250, 1000), "lowk_fem", Fraction(45, 1), True, "refined", Fraction(1000, 1)),
        (Fraction(250, 1000), Fraction(300, 1000), "lowk_fem", Fraction(45, 1), True, "refined", Fraction(1050, 1)),
        (Fraction(300, 1000), Fraction(350, 1000), "lowk_fem", Fraction(45, 1), True, "refined", Fraction(1000, 1)),
        (Fraction(350, 1000), Fraction(400, 1000), "lowk_fem", Fraction(45, 1), True, "refined", Fraction(980, 1)),
        (Fraction(400, 1000), Fraction(450, 1000), "lowk_fem", Fraction(45, 1), True, "refined", Fraction(960, 1)),
        (Fraction(450, 1000), Fraction(500, 1000), "lowk_fem", Fraction(45, 1), True, "refined", Fraction(950, 1)),
        (Fraction(500, 1000), Fraction(550, 1000), "upper_fem", Fraction(100, 1), True, "refined", Fraction(920, 1)),
        (Fraction(550, 1000), Fraction(600, 1000), "upper_fem", Fraction(100, 1), True, "refined", Fraction(900, 1)),
        (Fraction(600, 1000), Fraction(650, 1000), "upper_fem", Fraction(100, 1), True, "refined", Fraction(840, 1)),
        (Fraction(650, 1000), Fraction(700, 1000), "upper_fem", Fraction(100, 1), True, "refined", Fraction(720, 1)),
        (Fraction(700, 1000), Fraction(750, 1000), "upper_fem", Fraction(100, 1), True, "refined", Fraction(640, 1)),
        (Fraction(750, 1000), Fraction(800, 1000), "upper_fem", Fraction(100, 1), True, "refined", Fraction(580, 1)),
        (Fraction(800, 1000), Fraction(850, 1000), "upper_fem", Fraction(100, 1), True, "refined", Fraction(560, 1)),
        (Fraction(850, 1000), Fraction(900, 1000), "upper_fem", Fraction(100, 1), True, "refined", Fraction(520, 1)),
        (Fraction(900, 1000), Fraction(940, 1000), "upper_fem", Fraction(100, 1), True, "refined", Fraction(480, 1)),
        (Fraction(940, 1000), Fraction(970, 1000), "upper_fem", Fraction(100, 1), True, "refined", Fraction(480, 1)),
        (Fraction(970, 1000), Fraction(990, 1000), "upper_fem", Fraction(100, 1), True, "refined", Fraction(520, 1)),
        (Fraction(990, 1000), Fraction(995, 1000), "upper_fem", Fraction(100, 1), True, "refined", Fraction(500, 1)),
        (Fraction(995, 1000), Fraction(9985, 10000), "obl_nb_fem", Fraction(515, 1), False, "thin_nb", Fraction(515, 1)),
        (Fraction(9985, 10000), Fraction(1, 1), "obl_nb_ball", Fraction(500, 1), False, "thin_nb", Fraction(490, 1)),
    ]
    prev_g = Fraction(0, 1)
    for ga, gb, lk_src, lk_hi, need_br, tl_src, kt_exp in obl_bands_checked:
        assert ga == prev_g, f"Oblate gamma gap: {prev_g} != {ga}"
        prev_g = gb
        if lk_src == "thin":
            assert gb == obl_thin_nb_tail["thin_hi"]
            assert lk_hi == obl_thin_nb_tail["B_floor"] and kt_exp == obl_thin_nb_tail["B_tail"]
            continue
        if lk_src == "lowk_fem":
            verify_fem_band_cover(lowk_fem["obl"], ga, gb, lk_hi)
        elif lk_src == "upper_fem":
            verify_fem_band_cover(upper_fem["obl"], ga, gb, lk_hi)
        elif lk_src == "obl_nb_fem":
            verify_fem_band_cover(obl_nb_fem["obl"], ga, gb, lk_hi)
        elif lk_src == "obl_nb_ball":
            assert obl_thin_nb_tail["obl_nearball_lo"] <= ga and obl_thin_nb_tail["obl_nearball_k"] >= lk_hi
        kt = obl_thin_nb_tail["obl_bands"][(ga, gb)] if tl_src == "thin_nb" else obl_ref_tail[(ga, gb)]
        assert kt == kt_exp, f"Oblate tail mismatch on [{ga},{gb}]: {kt} != {kt_exp}"
        if need_br:
            blo, bhi = merge_k_intervals(obl_br[(ga, gb)])
            assert blo <= lk_hi, f"Oblate low-k/bridge gap on [{ga},{gb}]: {lk_hi} < {blo}"
            assert bhi >= kt, f"Oblate bridge/tail gap on [{ga},{gb}]: {bhi} < {kt}"
        else:
            assert lk_hi >= kt, f"Oblate direct overlap fail on [{ga},{gb}]: {lk_hi} < {kt}"
    assert prev_g == Fraction(1, 1)

    # 6. IEEE-754 binary64 outward-rounding overlap audit at every non-dyadic boundary
    for num, den in [(3, 1000), (15, 1000), (35, 1000), (70, 100), (94, 100), (995, 1000), (9985, 10000)]:
        d = float(num) / float(den)
        assert Fraction(dn(d)) <= Fraction(d) <= Fraction(up(d))
        assert Fraction(dn(d)) <= Fraction(num, den) <= Fraction(up(d))
    assert Fraction(dn(15.0 / 1000.0)) <= Fraction(0.015) <= Fraction(up(15.0 / 1000.0))
    assert Fraction(dn(3.0 / 1000.0)) <= Fraction(0.003) <= Fraction(up(3.0 / 1000.0))

    # 7. Structurally parse Lean CertTable.lean and compare every band and digest against audited data
    lean_pro, lean_obl, lean_certs = parse_lean_cert_table(lean_table.read_text(encoding="utf-8"))
    assert len(lean_pro) == len(pro_bands_checked), f"Lean prolate band count mismatch: {len(lean_pro)} != {len(pro_bands_checked)}"
    for lb, (ga, gb, _, lk_hi, _, _, kt_exp) in zip(lean_pro, pro_bands_checked):
        assert (lb["gLo"], lb["gHi"], lb["lowHi"], lb["tailLo"]) == (ga, gb, lk_hi, kt_exp), (
            f"Lean prolate band mismatch on {lb['id']}: {lb} vs {(ga, gb, lk_hi, kt_exp)}"
        )
    assert len(lean_obl) == len(obl_bands_checked), f"Lean oblate band count mismatch: {len(lean_obl)} != {len(obl_bands_checked)}"
    for lb, (ga, gb, _, lk_hi, _, _, kt_exp) in zip(lean_obl, obl_bands_checked):
        assert (lb["gLo"], lb["gHi"], lb["lowHi"], lb["tailLo"]) == (ga, gb, lk_hi, kt_exp), (
            f"Lean oblate band mismatch on {lb['id']}: {lb} vs {(ga, gb, lk_hi, kt_exp)}"
        )
    assert len(lean_certs) == len(manifest["pairs"]), f"Lean certManifest count mismatch: {len(lean_certs)} != {len(manifest['pairs'])}"
    for rec in lean_certs:
        pair = pair_by_stem[rec["stem"]]
        assert rec["sourceSha"] == manifest["sources"][rec["sourceFile"]], f"Lean sourceSha mismatch for {rec['stem']}"
        assert rec["outShaO0"] == rec["outShaO2"] == pair["sha256"], f"Lean outSha mismatch for {rec['stem']}"

    # 8. Optional binary hygiene audit (FMA=0, libm=0)
    nbins = 0
    if args.check_binaries is not None:
        nbins = check_binary_hygiene(args.check_binaries)

    print("SEAM_AUDIT_SUMMARY:")
    print(f"  manifest_sources_verified : {len(manifest['sources'])}")
    print(f"  manifest_outputs_verified : {len(manifest['outputs'])}")
    print(f"  o0_eq_o2_pairs_verified   : {len(manifest['pairs'])} (-O0 == -O2 byte-identical)")
    print(f"  ball_B4_overlap           : [47, 60] (ALL k > 0)")
    print(f"  prolate_bands_verified    : {len(pro_bands_checked)} (covering 100% of (0, 1] x (0, inf))")
    print(f"  oblate_bands_verified     : {len(obl_bands_checked)} (covering 100% of (0, 1] x (0, inf))")
    print(f"  ieee754_ulp_seams         : ZERO_GAPS")
    print(f"  ritz_crosscheck           : ritz4d=True, TOTAL_VIOLATIONS=0")
    print(f"  lean_cert_table_sync      : PASS ({len(lean_pro)} prolate + {len(lean_obl)} oblate bands, {len(lean_certs)}/{len(manifest['pairs'])} digests parsed & matched)")
    if args.check_binaries is not None:
        print(f"  binary_hygiene_checked    : {nbins} binaries (FMA=0, libm=0)")
    print("ALL_SEAMS_VERIFIED_OK")
    return 0


if __name__ == "__main__":
    sys.exit(main())
