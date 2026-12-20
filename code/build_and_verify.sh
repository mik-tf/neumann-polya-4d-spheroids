#!/usr/bin/env bash
set -euo pipefail

# Build all 10 standalone zero-libm C99 certifiers at -O0 and -O2 with -ffp-contract=off,
# -mno-fma, and -fno-builtin, audit FMA=0 and libm=0 across all 20 binaries, execute the
# certifiers at both -O0 and -O2 with SHA-256 byte-identity checks against pinned transcripts,
# and run the full dynamic seam and manifest audits.
#
# Usage:
#   bash code/build_and_verify.sh [OUT_DIR] [--quick | --all]
# Default mode is --quick (builds all 10 certifiers, re-runs the 5 fast certifiers at -O0 and -O2,
# and checks all 15 pinned transcripts); pass --all to re-run all 10 certifiers (15 transcripts,
# including the multi-minute finite-element and Carlson bridges) from scratch.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PAPER_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
OUT_DIR=""
MODE="quick"

for arg in "$@"; do
    case "$arg" in
        --quick) MODE="quick" ;;
        --all)   MODE="all" ;;
        *)       OUT_DIR="$arg" ;;
    esac
done

if [ -z "$OUT_DIR" ]; then
    OUT_DIR="$(dirname "$PAPER_DIR")/neumann_polya_4d_build_audit"
fi
mkdir -p "$OUT_DIR/bin" "$OUT_DIR/run"

FLAGS="-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin"
PTH_FILES="cert4d_fem_upper_bridge.c cert4d_oblate_nearball_fem.c cert4d_oblate_refined_tail.c cert4d_lowk_fem_floor.c cert4d_prolate_carlson_bridge.c cert4d_oblate_carlson_bridge.c"

for f in "$PAPER_DIR"/code/cert4d_*.c; do
    base="$(basename "$f" .c)"
    extra=""
    case " $PTH_FILES " in
        *" $base.c "*) extra="-pthread" ;;
    esac
    for opt in O0 O2; do
        bin="$OUT_DIR/bin/${base}_${opt}"
        gcc "-${opt}" $FLAGS "$f" $extra -o "$bin"
        fma="$(objdump -d "$bin" | grep -cE '\bv?(fmadd|fmsub|fnmadd|fnmsub)' || true)"
        libm="$(readelf -d "$bin" | grep -c 'libm\.so' || true)"
        if [ "$fma" -ne 0 ] || [ "$libm" -ne 0 ]; then
            echo "FAIL binary hygiene $bin: FMA=$fma libm=$libm" >&2
            exit 1
        fi
    done
    echo "BUILD_OK $base (-O0/-O2, FMA=0, libm=0)"
done

verify_pair() {
    local bin_base="$1"
    local res_base="$2"
    shift 2
    "$OUT_DIR/bin/${bin_base}_O0" "$@" > "$OUT_DIR/run/${res_base}_O0.out"
    "$OUT_DIR/bin/${bin_base}_O2" "$@" > "$OUT_DIR/run/${res_base}_O2.out"
    local h0 h2 hp
    h0="$(sha256sum "$OUT_DIR/run/${res_base}_O0.out" | awk '{print $1}')"
    h2="$(sha256sum "$OUT_DIR/run/${res_base}_O2.out" | awk '{print $1}')"
    hp="$(sha256sum "$PAPER_DIR/results/${res_base}_O0.out" | awk '{print $1}')"
    if [ "$h0" != "$h2" ] || [ "$h0" != "$hp" ]; then
        echo "FAIL SHA-256 mismatch $res_base: -O0=$h0 -O2=$h2 pinned=$hp" >&2
        exit 1
    fi
    echo "RUN_OK $res_base (-O0 == -O2 == pinned, sha256=$h0)"
}

verify_pair cert4d_ball ball
verify_pair cert4d_prolate_nearball_tail prolate_nearball_tail
verify_pair cert4d_oblate_thin_nearball_tail oblate_thin_nearball_tail
verify_pair cert4d_prolate_thin_tail prolate_thin_tail
verify_pair cert4d_lowk_fem_floor lowk_fem_floor

if [ "$MODE" = "all" ]; then
    verify_pair cert4d_fem_upper_bridge fem_upper_bridge
    verify_pair cert4d_oblate_nearball_fem oblate_nearball_fem
    verify_pair cert4d_oblate_refined_tail oblate_refined_tail
    verify_pair cert4d_prolate_carlson_bridge prolate_carlson_bridge
    verify_pair cert4d_oblate_carlson_bridge oblate_carlson_bridge_part1 1
    verify_pair cert4d_oblate_carlson_bridge oblate_carlson_bridge_part2a 21
    verify_pair cert4d_oblate_carlson_bridge oblate_carlson_bridge_part2b 22
    verify_pair cert4d_oblate_carlson_bridge oblate_carlson_bridge_part3a 31
    verify_pair cert4d_oblate_carlson_bridge oblate_carlson_bridge_part3b 32
    verify_pair cert4d_oblate_carlson_bridge oblate_carlson_bridge_part4 4
fi

python3 "$PAPER_DIR/code/verify_all_seams.py" --check-binaries "$OUT_DIR/bin"
python3 "$PAPER_DIR/code/crosscheck_manifest.py"
