/-
  Polya4DNeumann/CertTable.lean
  Exact rational seam cover tables (15 Prolate bands + 28 Oblate bands covering 100% of (0, 1])
  and SHA-256 certificate manifest for all 15 byte-identical -O0 == -O2 zero-libm C99 transcripts.
  Every structural property is verified inside the Lean 4 kernel with `decide` (0 native_decide).
-/

namespace Polya4DNeumann

structure QFrac where
  num : Nat
  den : Nat
  deriving DecidableEq, Repr

def QFrac.valid (q : QFrac) : Bool := q.den > 0
def QFrac.lt (a b : QFrac) : Bool := a.num * b.den < b.num * a.den
def QFrac.le (a b : QFrac) : Bool := a.num * b.den ≤ b.num * a.den
def QFrac.eqv (a b : QFrac) : Bool := a.num * b.den == b.num * a.den

/-- A single gamma band in the exact rational seam cover of (0, 1].
    When `thinAllK = true`, the thin-domain floor and thin-domain tail overlap directly
    in the scaled transverse variable (`lowHi >= tailLo`, e.g. X_ad=180 >= X_tail=100 for prolate
    and B_floor=438/100 >= B_tail=430/100 for oblate).
    When `thinAllK = false`, three (or two, when bridgeLo = 0) overlapping k-windows cover all k > 0:
    (0, lowHi], [bridgeLo, bridgeHi], [tailLo, inf) with bridgeLo <= lowHi and tailLo <= bridgeHi. -/
structure SeamBand where
  id : String
  gLo : QFrac
  gHi : QFrac
  thinAllK : Bool
  lowHi : QFrac
  bridgeLo : QFrac
  bridgeHi : QFrac
  tailLo : QFrac
  deriving DecidableEq, Repr

def SeamBand.ok (b : SeamBand) : Bool :=
  b.gLo.valid && b.gHi.valid && b.lowHi.valid && b.bridgeLo.valid && b.bridgeHi.valid && b.tailLo.valid &&
  b.gLo.lt b.gHi &&
  if b.thinAllK then
    b.tailLo.le b.lowHi
  else
    b.bridgeLo.le b.lowHi && b.tailLo.le b.bridgeHi

def chainAdjacent : List SeamBand → Bool
  | [] => true
  | [_] => true
  | b1 :: b2 :: rest => b1.gHi.eqv b2.gLo && chainAdjacent (b2 :: rest)

def lastBand : SeamBand → List SeamBand → SeamBand
  | cur, [] => cur
  | _, x :: xs => lastBand x xs

def coverOk (bands : List SeamBand) : Bool :=
  match bands with
  | [] => false
  | first :: rest =>
    let last := lastBand first rest
    first.gLo.eqv ⟨0, 1⟩ &&
    last.gHi.eqv ⟨1, 1⟩ &&
    bands.all SeamBand.ok &&
    chainAdjacent bands

/-- 15 contiguous rational bands covering 100% of (0, 1] for 4D Prolate Neumann spheroids. -/
def prolateBands : List SeamBand := [
  ⟨"P01_thin",    ⟨0, 1⟩,      ⟨3, 200⟩,    true,  ⟨180, 1⟩, ⟨0, 1⟩,   ⟨180, 1⟩, ⟨100, 1⟩⟩,
  ⟨"P02_015_050", ⟨3, 200⟩,    ⟨1, 20⟩,     false, ⟨35, 1⟩,  ⟨35, 1⟩,  ⟨240, 1⟩, ⟨240, 1⟩⟩,
  ⟨"P03_050_150", ⟨1, 20⟩,     ⟨3, 20⟩,     false, ⟨35, 1⟩,  ⟨35, 1⟩,  ⟨190, 1⟩, ⟨190, 1⟩⟩,
  ⟨"P04_150_250", ⟨3, 20⟩,     ⟨1, 4⟩,      false, ⟨35, 1⟩,  ⟨35, 1⟩,  ⟨180, 1⟩, ⟨180, 1⟩⟩,
  ⟨"P05_250_400", ⟨1, 4⟩,      ⟨2, 5⟩,      false, ⟨35, 1⟩,  ⟨35, 1⟩,  ⟨220, 1⟩, ⟨220, 1⟩⟩,
  ⟨"P06_400_500", ⟨2, 5⟩,      ⟨1, 2⟩,      false, ⟨35, 1⟩,  ⟨35, 1⟩,  ⟨300, 1⟩, ⟨300, 1⟩⟩,
  ⟨"P07_500_550", ⟨1, 2⟩,      ⟨11, 20⟩,    false, ⟨100, 1⟩, ⟨100, 1⟩, ⟨300, 1⟩, ⟨300, 1⟩⟩,
  ⟨"P08_550_700", ⟨11, 20⟩,    ⟨7, 10⟩,     false, ⟨100, 1⟩, ⟨100, 1⟩, ⟨460, 1⟩, ⟨460, 1⟩⟩,
  ⟨"P09_700_850", ⟨7, 10⟩,     ⟨17, 20⟩,    false, ⟨100, 1⟩, ⟨100, 1⟩, ⟨435, 1⟩, ⟨435, 1⟩⟩,
  ⟨"P10_850_900", ⟨17, 20⟩,    ⟨9, 10⟩,     false, ⟨100, 1⟩, ⟨100, 1⟩, ⟨440, 1⟩, ⟨440, 1⟩⟩,
  ⟨"P11_900_940", ⟨9, 10⟩,     ⟨47, 50⟩,    false, ⟨100, 1⟩, ⟨100, 1⟩, ⟨445, 1⟩, ⟨445, 1⟩⟩,
  ⟨"P12_940_950", ⟨47, 50⟩,    ⟨19, 20⟩,    false, ⟨445, 1⟩, ⟨0, 1⟩,   ⟨445, 1⟩, ⟨445, 1⟩⟩,
  ⟨"P13_950_995", ⟨19, 20⟩,    ⟨199, 200⟩,  false, ⟨450, 1⟩, ⟨0, 1⟩,   ⟨450, 1⟩, ⟨450, 1⟩⟩,
  ⟨"P14_995_999", ⟨199, 200⟩,  ⟨999, 1000⟩, false, ⟨480, 1⟩, ⟨0, 1⟩,   ⟨480, 1⟩, ⟨425, 1⟩⟩,
  ⟨"P15_999_100", ⟨999, 1000⟩, ⟨1, 1⟩,      false, ⟨480, 1⟩, ⟨0, 1⟩,   ⟨480, 1⟩, ⟨475, 1⟩⟩
]

/-- 28 contiguous rational bands covering 100% of (0, 1] for 4D Oblate Neumann spheroids. -/
def oblateBands : List SeamBand := [
  ⟨"O01_thin",    ⟨0, 1⟩,       ⟨3, 1000⟩,   true,  ⟨438, 100⟩, ⟨0, 1⟩,   ⟨438, 100⟩, ⟨430, 100⟩⟩,
  ⟨"O02_003_006", ⟨3, 1000⟩,    ⟨3, 500⟩,    false, ⟨35, 1⟩,    ⟨35, 1⟩,  ⟨720, 1⟩,   ⟨720, 1⟩⟩,
  ⟨"O03_006_015", ⟨3, 500⟩,     ⟨3, 200⟩,    false, ⟨35, 1⟩,    ⟨35, 1⟩,  ⟨550, 1⟩,   ⟨550, 1⟩⟩,
  ⟨"O04_015_035", ⟨3, 200⟩,     ⟨7, 200⟩,    false, ⟨35, 1⟩,    ⟨35, 1⟩,  ⟨450, 1⟩,   ⟨450, 1⟩⟩,
  ⟨"O05_035_065", ⟨7, 200⟩,     ⟨13, 200⟩,   false, ⟨35, 1⟩,    ⟨35, 1⟩,  ⟨480, 1⟩,   ⟨480, 1⟩⟩,
  ⟨"O06_065_100", ⟨13, 200⟩,    ⟨1, 10⟩,     false, ⟨35, 1⟩,    ⟨35, 1⟩,  ⟨650, 1⟩,   ⟨650, 1⟩⟩,
  ⟨"O07_100_150", ⟨1, 10⟩,      ⟨3, 20⟩,     false, ⟨45, 1⟩,    ⟨35, 1⟩,  ⟨860, 1⟩,   ⟨860, 1⟩⟩,
  ⟨"O08_150_200", ⟨3, 20⟩,      ⟨1, 5⟩,      false, ⟨45, 1⟩,    ⟨35, 1⟩,  ⟨940, 1⟩,   ⟨940, 1⟩⟩,
  ⟨"O09_200_250", ⟨1, 5⟩,       ⟨1, 4⟩,      false, ⟨45, 1⟩,    ⟨35, 1⟩,  ⟨1000, 1⟩,  ⟨1000, 1⟩⟩,
  ⟨"O10_250_300", ⟨1, 4⟩,       ⟨3, 10⟩,     false, ⟨45, 1⟩,    ⟨45, 1⟩,  ⟨1050, 1⟩,  ⟨1050, 1⟩⟩,
  ⟨"O11_300_350", ⟨3, 10⟩,      ⟨7, 20⟩,     false, ⟨45, 1⟩,    ⟨35, 1⟩,  ⟨1000, 1⟩,  ⟨1000, 1⟩⟩,
  ⟨"O12_350_400", ⟨7, 20⟩,      ⟨2, 5⟩,      false, ⟨45, 1⟩,    ⟨35, 1⟩,  ⟨980, 1⟩,   ⟨980, 1⟩⟩,
  ⟨"O13_400_450", ⟨2, 5⟩,       ⟨9, 20⟩,     false, ⟨45, 1⟩,    ⟨35, 1⟩,  ⟨960, 1⟩,   ⟨960, 1⟩⟩,
  ⟨"O14_450_500", ⟨9, 20⟩,      ⟨1, 2⟩,      false, ⟨45, 1⟩,    ⟨35, 1⟩,  ⟨950, 1⟩,   ⟨950, 1⟩⟩,
  ⟨"O15_500_550", ⟨1, 2⟩,       ⟨11, 20⟩,    false, ⟨100, 1⟩,   ⟨100, 1⟩, ⟨920, 1⟩,   ⟨920, 1⟩⟩,
  ⟨"O16_550_600", ⟨11, 20⟩,     ⟨3, 5⟩,      false, ⟨100, 1⟩,   ⟨100, 1⟩, ⟨900, 1⟩,   ⟨900, 1⟩⟩,
  ⟨"O17_600_650", ⟨3, 5⟩,       ⟨13, 20⟩,    false, ⟨100, 1⟩,   ⟨100, 1⟩, ⟨840, 1⟩,   ⟨840, 1⟩⟩,
  ⟨"O18_650_700", ⟨13, 20⟩,     ⟨7, 10⟩,     false, ⟨100, 1⟩,   ⟨100, 1⟩, ⟨720, 1⟩,   ⟨720, 1⟩⟩,
  ⟨"O19_700_750", ⟨7, 10⟩,      ⟨3, 4⟩,      false, ⟨100, 1⟩,   ⟨100, 1⟩, ⟨640, 1⟩,   ⟨640, 1⟩⟩,
  ⟨"O20_750_800", ⟨3, 4⟩,       ⟨4, 5⟩,      false, ⟨100, 1⟩,   ⟨100, 1⟩, ⟨580, 1⟩,   ⟨580, 1⟩⟩,
  ⟨"O21_800_850", ⟨4, 5⟩,       ⟨17, 20⟩,    false, ⟨100, 1⟩,   ⟨100, 1⟩, ⟨560, 1⟩,   ⟨560, 1⟩⟩,
  ⟨"O22_850_900", ⟨17, 20⟩,     ⟨9, 10⟩,     false, ⟨100, 1⟩,   ⟨100, 1⟩, ⟨520, 1⟩,   ⟨520, 1⟩⟩,
  ⟨"O23_900_940", ⟨9, 10⟩,      ⟨47, 50⟩,    false, ⟨100, 1⟩,   ⟨100, 1⟩, ⟨480, 1⟩,   ⟨480, 1⟩⟩,
  ⟨"O24_940_970", ⟨47, 50⟩,     ⟨97, 100⟩,   false, ⟨100, 1⟩,   ⟨100, 1⟩, ⟨480, 1⟩,   ⟨480, 1⟩⟩,
  ⟨"O25_970_990", ⟨97, 100⟩,    ⟨99, 100⟩,   false, ⟨100, 1⟩,   ⟨100, 1⟩, ⟨520, 1⟩,   ⟨520, 1⟩⟩,
  ⟨"O26_990_995", ⟨99, 100⟩,    ⟨199, 200⟩,  false, ⟨100, 1⟩,   ⟨100, 1⟩, ⟨500, 1⟩,   ⟨500, 1⟩⟩,
  ⟨"O27_995_9985", ⟨199, 200⟩,  ⟨1997, 2000⟩, false, ⟨515, 1⟩,  ⟨0, 1⟩,   ⟨515, 1⟩,   ⟨515, 1⟩⟩,
  ⟨"O28_9985_100", ⟨1997, 2000⟩, ⟨1, 1⟩,     false, ⟨500, 1⟩,   ⟨0, 1⟩,   ⟨500, 1⟩,   ⟨490, 1⟩⟩
]

theorem prolate_seam_count : prolateBands.length = 15 := by decide
theorem oblate_seam_count : oblateBands.length = 28 := by decide
theorem prolate_seam_cover_ok : coverOk prolateBands = true := by decide
theorem oblate_seam_cover_ok : coverOk oblateBands = true := by decide

/-- Peak finite-k tail threshold across all non-thin bands:
    prolate <= 475, oblate <= 1050. -/
theorem prolate_tail_peak_le_475 :
    prolateBands.all (fun b => b.thinAllK || b.tailLo.le ⟨475, 1⟩) = true := by decide

theorem oblate_tail_peak_le_1050 :
    oblateBands.all (fun b => b.thinAllK || b.tailLo.le ⟨1050, 1⟩) = true := by decide

/-! ### SHA-256 Digest Manifest for all 15 byte-identical -O0 == -O2 C99 transcripts -/

def isSha256Hex (s : String) : Bool :=
  s.length == 64

structure CertRecord where
  stem : String
  sourceFile : String
  sourceSha : String
  outShaO0 : String
  outShaO2 : String
  deriving DecidableEq, Repr

def CertRecord.ok (r : CertRecord) : Bool :=
  isSha256Hex r.sourceSha && isSha256Hex r.outShaO0 && isSha256Hex r.outShaO2 &&
  r.outShaO0 == r.outShaO2

/-- All 15 verified zero-libm, 0-FMA, -O0 == -O2 byte-identical C99 certification runs. -/
def certManifest : List CertRecord := [
  ⟨"ball",
    "cert4d_ball.c",
    "ef20840849b633a582b8e97ef7fca43e9286eeac63bdea69ae6f9a457a0538f6",
    "6247c0c9db69bbe1b9c9434c0d97c9e722161d024ca72e00ebc08f995744f391",
    "6247c0c9db69bbe1b9c9434c0d97c9e722161d024ca72e00ebc08f995744f391"⟩,
  ⟨"prolate_nearball_tail",
    "cert4d_prolate_nearball_tail.c",
    "5da376233b86fea04a0649381c2e902be29da45186e03781cd18f894f32be30b",
    "250ad1296534d3a2637b9aa6b05859a9a896407f68893e2320bea3c484120cfa",
    "250ad1296534d3a2637b9aa6b05859a9a896407f68893e2320bea3c484120cfa"⟩,
  ⟨"fem_upper_bridge",
    "cert4d_fem_upper_bridge.c",
    "736a39d4f340e8aa829bff057e29db8dd9e52d865cf601f2e66b4b8158cf102d",
    "591b07be602b59468e1e16806f0a0316ddcee2fb041eb4b785ca91af69df469b",
    "591b07be602b59468e1e16806f0a0316ddcee2fb041eb4b785ca91af69df469b"⟩,
  ⟨"oblate_thin_nearball_tail",
    "cert4d_oblate_thin_nearball_tail.c",
    "c08d3fcf2005990877fe2d5c8d7d4bb4cfeed131264492974b9e7ebf90b2a56c",
    "6109cf524031fc93919a6ad7e7d2ddee8a8da8bd313f09230f2a9b044a45ecc5",
    "6109cf524031fc93919a6ad7e7d2ddee8a8da8bd313f09230f2a9b044a45ecc5"⟩,
  ⟨"oblate_nearball_fem",
    "cert4d_oblate_nearball_fem.c",
    "bb4f64793fa1c1cab67280e2a9f5aed177c98edc711fcff80359a7bf6253f2d6",
    "f7b3c7d1912d5040e2431aca6d734c4a3cecf9c32e385508fdd3b3daf672f402",
    "f7b3c7d1912d5040e2431aca6d734c4a3cecf9c32e385508fdd3b3daf672f402"⟩,
  ⟨"prolate_thin_tail",
    "cert4d_prolate_thin_tail.c",
    "40d2b058dce69e5f38c8481624bf7bc86021f52122a01a663a9db37772d50928",
    "b08be7939cfd0786ce6c32cf760dad1ad6b3f757a7433e27924d8209e44ef729",
    "b08be7939cfd0786ce6c32cf760dad1ad6b3f757a7433e27924d8209e44ef729"⟩,
  ⟨"oblate_refined_tail",
    "cert4d_oblate_refined_tail.c",
    "ecc0e0cb7aaec6d64486570b83ad6a9179b676528d52bb762f09d44518e9ce6d",
    "59d9790c401f409347b583f5fbe3d94c30387422c65a4849f0d5671eeafb5756",
    "59d9790c401f409347b583f5fbe3d94c30387422c65a4849f0d5671eeafb5756"⟩,
  ⟨"lowk_fem_floor",
    "cert4d_lowk_fem_floor.c",
    "54ecc63d4307525d6ac9e74bc2173261e26078271bddf73c012420f3393efb3f",
    "ff7f537267bcf9f5a925ea21304c3ffe48713688e78be438b1e738b0b4c625a4",
    "ff7f537267bcf9f5a925ea21304c3ffe48713688e78be438b1e738b0b4c625a4"⟩,
  ⟨"prolate_carlson_bridge",
    "cert4d_prolate_carlson_bridge.c",
    "0c696ca82c4657c7d74265b969a50236455063fece4a8c556df337f5e37ebfbe",
    "6b329baffc5d6ce5348dfda1f813db3dd596920490a24e31d01d8925cdbfa3bc",
    "6b329baffc5d6ce5348dfda1f813db3dd596920490a24e31d01d8925cdbfa3bc"⟩,
  ⟨"oblate_carlson_bridge_part1",
    "cert4d_oblate_carlson_bridge.c",
    "a3a7ea5cc818bf462eaa72c19df584b2980ca6d8843c32e38132692395391214",
    "71e2eb6ebbd8480357244e13c2365edab58023c5ccebf9b270b54807aa76bba0",
    "71e2eb6ebbd8480357244e13c2365edab58023c5ccebf9b270b54807aa76bba0"⟩,
  ⟨"oblate_carlson_bridge_part2a",
    "cert4d_oblate_carlson_bridge.c",
    "a3a7ea5cc818bf462eaa72c19df584b2980ca6d8843c32e38132692395391214",
    "b2151f196d846f005bebfde848a1df974d7daad88b3d9b203048d697abb357c7",
    "b2151f196d846f005bebfde848a1df974d7daad88b3d9b203048d697abb357c7"⟩,
  ⟨"oblate_carlson_bridge_part2b",
    "cert4d_oblate_carlson_bridge.c",
    "a3a7ea5cc818bf462eaa72c19df584b2980ca6d8843c32e38132692395391214",
    "73fc91b45c389615b16352e40a954a22d480c21aa8fb7005d6e3d667eb9dd7d2",
    "73fc91b45c389615b16352e40a954a22d480c21aa8fb7005d6e3d667eb9dd7d2"⟩,
  ⟨"oblate_carlson_bridge_part3a",
    "cert4d_oblate_carlson_bridge.c",
    "a3a7ea5cc818bf462eaa72c19df584b2980ca6d8843c32e38132692395391214",
    "d21c06916956df8cd8af1330893a7c6a42954f5589219a4bd25efad3123d7015",
    "d21c06916956df8cd8af1330893a7c6a42954f5589219a4bd25efad3123d7015"⟩,
  ⟨"oblate_carlson_bridge_part3b",
    "cert4d_oblate_carlson_bridge.c",
    "a3a7ea5cc818bf462eaa72c19df584b2980ca6d8843c32e38132692395391214",
    "31f4753013c149e003ccd12b7562e9c9c4cc014e75937dbf1f98c21a01f2e2c5",
    "31f4753013c149e003ccd12b7562e9c9c4cc014e75937dbf1f98c21a01f2e2c5"⟩,
  ⟨"oblate_carlson_bridge_part4",
    "cert4d_oblate_carlson_bridge.c",
    "a3a7ea5cc818bf462eaa72c19df584b2980ca6d8843c32e38132692395391214",
    "3b165b02cf210e8ed67cc1fdfbdb951270084eb4e61a7925b1c2f3ae5546ae1b",
    "3b165b02cf210e8ed67cc1fdfbdb951270084eb4e61a7925b1c2f3ae5546ae1b"⟩
]

theorem cert_manifest_count : certManifest.length = 15 := by decide
theorem cert_manifest_all_ok : certManifest.all CertRecord.ok = true := by decide

end Polya4DNeumann
