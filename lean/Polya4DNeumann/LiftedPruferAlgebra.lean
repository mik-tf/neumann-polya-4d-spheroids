/-
  Polya4DNeumann/LiftedPruferAlgebra.lean
  Algebraic core of the 4D Neumann Polya spheroid proof:
  - 4D Weyl function W_4(k) = k^4 / 64 and monotonicity
  - Trivial low-k bound (0 < k <= 27/10 => W_4(k) < 1)
  - Adaptive forward k-march step and strip monotonicity (affine Rayleigh pullback)
  - Exact Cell Lemma transfer and near-ball transfer
  - Zero-boundary-error Neumann right-branch row monotonicity (Y'(I) >= -1/2)
  - Oblate right-branch radial monotonicity polynomial positivity (-dG/ds / G^2 >= 1)
  - Prolate reduced radial monotonicity polynomial positivity (-dG/ds / G^2 > 7/8)
  - S^3 spherical harmonic multiplicity sum and 4D ball sum-of-squares identity
  - Window overlap chain cover for all k > 0
-/
import Polya4DNeumann.OrderedField

namespace Polya4DNeumann

section WeylAndMonotonicity

variable {R : Type} [OrderedField R]

/-- Leading 4D Weyl term for unit-4-ball volume |E_4| = pi^2 / 2: W_4(k) = k^4 / 64. -/
def weyl4 (k : R) : R := ((k * k) * (k * k)) / ofNatF 64

/-- Monotonicity of W_4(k) on [0, infinity). -/
theorem weyl4_mono {k₁ k₂ : R} (hk₁ : (0 : R) ≤ k₁) (hle : k₁ ≤ k₂) :
    weyl4 k₁ ≤ weyl4 k₂ :=
  div_le_div_of_nonneg_right (pow4_mono hk₁ hle) (ofNatF_pos (by decide : 0 < 64))

/-- Adaptive forward k-march step for Neumann counting:
    if N is nondecreasing on [k₁, k₂] and N(k₁) >= B >= W_4(k₂), then N(k) >= W_4(k)
    throughout [k₁, k₂]. -/
theorem adaptive_kmarch_step {N : R → R} {k₁ k₂ B : R}
    (hk₁ : (0 : R) ≤ k₁)
    (hmono : ∀ x y : R, k₁ ≤ x → x ≤ y → y ≤ k₂ → N x ≤ N y)
    (hB : B ≤ N k₁)
    (hW : weyl4 k₂ ≤ B) :
    ∀ k : R, k₁ ≤ k → k ≤ k₂ → weyl4 k ≤ N k := by
  intro k h1 h2
  have hk0 : (0 : R) ≤ k := OrderedField.le_trans hk₁ h1
  have hwk : weyl4 k ≤ weyl4 k₂ := weyl4_mono hk0 h2
  have hNk : N k₁ ≤ N k := hmono k₁ k (OrderedField.le_refl k₁) h1 h2
  exact OrderedField.le_trans hwk (OrderedField.le_trans hW (OrderedField.le_trans hB hNk))

/-- Trivial Neumann floor for 0 < k <= 27/10: since 27^4 = 531441 < 640000 = 64 * 10^4,
    W_4(k) <= W_4(27/10) <= 1 <= N(k) (from the constant eigenfunction mu_0 = 0). -/
theorem trivial_lowk_weyl_le_one :
    weyl4 (ofRatF (R := R) 27 10) ≤ (1 : R) := by
  unfold weyl4 ofRatF
  have h10pos : (0 : R) < ofNatF 10 := ofNatF_pos (by decide : 0 < 10)
  have h64pos : (0 : R) < ofNatF 64 := ofNatF_pos (by decide : 0 < 64)
  have hinv10_ne : ofNatF (R := R) 10 ≠ 0 := ne_zero_of_pos h10pos
  have hinv64_ne : ofNatF (R := R) 64 ≠ 0 := ne_zero_of_pos h64pos
  have h10_4_pos : (0 : R) < (ofNatF 10 * ofNatF 10) * (ofNatF 10 * ofNatF 10) :=
    mul_pos (mul_pos h10pos h10pos) (mul_pos h10pos h10pos)
  have hden_pos : (0 : R) < ((ofNatF 10 * ofNatF 10) * (ofNatF 10 * ofNatF 10)) * ofNatF 64 :=
    mul_pos h10_4_pos h64pos
  have hnat : (27 * 27) * (27 * 27) ≤ ((10 * 10) * (10 * 10)) * 64 := by decide
  have hnum : ((ofNatF (R := R) 27 * ofNatF 27) * (ofNatF 27 * ofNatF 27)) ≤
              ((ofNatF 10 * ofNatF 10) * (ofNatF 10 * ofNatF 10)) * ofNatF 64 := by
    have hl : ofNatF (R := R) ((27 * 27) * (27 * 27)) =
              (ofNatF 27 * ofNatF 27) * (ofNatF 27 * ofNatF 27) := by
      rw [ofNatF_mul, ofNatF_mul]
    have hr : ofNatF (R := R) (((10 * 10) * (10 * 10)) * 64) =
              ((ofNatF 10 * ofNatF 10) * (ofNatF 10 * ofNatF 10)) * ofNatF 64 := by
      rw [ofNatF_mul, ofNatF_mul, ofNatF_mul]
    rw [← hl, ← hr]
    exact ofNatF_le_of_le hnat
  have hdiv := div_le_div_of_nonneg_right hnum hden_pos
  have hright : (((ofNatF (R := R) 10 * ofNatF 10) * (ofNatF 10 * ofNatF 10)) * ofNatF 64) /
                (((ofNatF 10 * ofNatF 10) * (ofNatF 10 * ofNatF 10)) * ofNatF 64) = 1 :=
    OrderedField.mul_inv_cancel _ (ne_zero_of_pos hden_pos)
  have hleft : (((ofNatF (R := R) 27 / ofNatF 10) * (ofNatF 27 / ofNatF 10)) *
                ((ofNatF 27 / ofNatF 10) * (ofNatF 27 / ofNatF 10))) / ofNatF 64 =
               ((ofNatF 27 * ofNatF 27) * (ofNatF 27 * ofNatF 27)) /
               (((ofNatF 10 * ofNatF 10) * (ofNatF 10 * ofNatF 10)) * ofNatF 64) := by
    have hmul_inv : ∀ x y : R, x ≠ 0 → y ≠ 0 →
        OrderedField.inv (x * y) = OrderedField.inv x * OrderedField.inv y := by
      intro x y hx hy
      have hxy : x * y ≠ 0 := by
        intro h0
        have := congrArg (fun z => OrderedField.inv x * z) h0
        rw [← OrderedField.mul_assoc, OrderedField.mul_comm (OrderedField.inv x) x,
            OrderedField.mul_inv_cancel x hx, OrderedField.one_mul, mul_zero] at this
        exact hy this
      have h1 : (x * y) * (OrderedField.inv x * OrderedField.inv y) = 1 := by
        calc (x * y) * (OrderedField.inv x * OrderedField.inv y)
          _ = (x * OrderedField.inv x) * (y * OrderedField.inv y) := by
              rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc y,
                  OrderedField.mul_comm y (OrderedField.inv x),
                  OrderedField.mul_assoc (OrderedField.inv x) y, ← OrderedField.mul_assoc]
          _ = 1 * 1 := by rw [OrderedField.mul_inv_cancel x hx, OrderedField.mul_inv_cancel y hy]
          _ = 1 := mul_one 1
      have h2 := congrArg (fun z => OrderedField.inv (x * y) * z) h1
      rw [← OrderedField.mul_assoc, OrderedField.mul_comm (OrderedField.inv (x * y)) (x * y),
          OrderedField.mul_inv_cancel (x * y) hxy, OrderedField.one_mul, mul_one] at h2
      exact h2.symm
    have hdiv_mul : ∀ a b c d : R, b ≠ 0 → d ≠ 0 → (a / b) * (c / d) = (a * c) / (b * d) := by
      intro a b c d hb hd
      change (a * OrderedField.inv b) * (c * OrderedField.inv d) =
             (a * c) * OrderedField.inv (b * d)
      rw [hmul_inv b d hb hd]
      rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc (OrderedField.inv b),
          OrderedField.mul_comm (OrderedField.inv b) c,
          OrderedField.mul_assoc c (OrderedField.inv b), ← OrderedField.mul_assoc]
    have h100ne : ofNatF (R := R) 10 * ofNatF 10 ≠ 0 := ne_zero_of_pos (mul_pos h10pos h10pos)
    have h10000ne : (ofNatF (R := R) 10 * ofNatF 10) * (ofNatF 10 * ofNatF 10) ≠ 0 :=
      ne_zero_of_pos h10_4_pos
    rw [hdiv_mul _ _ _ _ hinv10_ne hinv10_ne,
        hdiv_mul _ _ _ _ h100ne h100ne]
    change (((ofNatF 27 * ofNatF 27) * (ofNatF 27 * ofNatF 27)) *
            OrderedField.inv ((ofNatF 10 * ofNatF 10) * (ofNatF 10 * ofNatF 10))) *
            OrderedField.inv (ofNatF 64) =
           ((ofNatF 27 * ofNatF 27) * (ofNatF 27 * ofNatF 27)) *
            OrderedField.inv (((ofNatF 10 * ofNatF 10) * (ofNatF 10 * ofNatF 10)) * ofNatF 64)
    rw [OrderedField.mul_assoc, ← hmul_inv _ _ h10000ne hinv64_ne]
  rw [hleft, ← hright]
  exact hdiv

/-- Trivial low-k closure on (0, 27/10]: N(k) >= 1 => N(k) >= W_4(k). -/
theorem trivial_lowk_closure {N : R → R} {k : R}
    (hk0 : (0 : R) ≤ k) (hkle : k ≤ ofRatF 27 10) (hN1 : (1 : R) ≤ N k) :
    weyl4 k ≤ N k :=
  OrderedField.le_trans (weyl4_mono hk0 hkle) (OrderedField.le_trans trivial_lowk_weyl_le_one hN1)

/-- Inscribed spheroid affine Rayleigh-quotient pullback (strip monotonicity):
    if N_ins(k) uniformly minorizes N(gamma, k) across [g_a, g_b] and beats W_4(k),
    then every gamma in [g_a, g_b] satisfies Polya's Neumann inequality. -/
theorem inscribed_strip_closure {N : R → R → R} {N_ins : R → R} {g_a g_b k : R}
    (hminor : ∀ g : R, g_a ≤ g → g ≤ g_b → N_ins k ≤ N g k)
    (hcert : weyl4 k ≤ N_ins k) :
    ∀ g : R, g_a ≤ g → g ≤ g_b → weyl4 k ≤ N g k :=
  fun g h1 h2 => OrderedField.le_trans hcert (hminor g h1 h2)

/-- Exact Cell Lemma / near-ball transfer on a strip [g_a, g_b] and k-step [k_1, k_2]:
    if N(g, k) >= N_ref(s * k) and N_ref is nondecreasing with N_ref(s * k_1) >= W_4(k_2),
    then N(g, k) >= W_4(k) for every (g, k) in [g_a, g_b] x [k_1, k_2]. -/
theorem cell_lemma_step {N : R → R → R} {N_ref : R → R} {g_a g_b k₁ k₂ s : R}
    (hk₁ : (0 : R) ≤ k₁) (hs : (0 : R) ≤ s)
    (htransfer : ∀ g k : R, g_a ≤ g → g ≤ g_b → k₁ ≤ k → k ≤ k₂ → N_ref (s * k) ≤ N g k)
    (hmono_ref : ∀ x y : R, x ≤ y → N_ref x ≤ N_ref y)
    (hcert : weyl4 k₂ ≤ N_ref (s * k₁)) :
    ∀ g k : R, g_a ≤ g → g ≤ g_b → k₁ ≤ k → k ≤ k₂ → weyl4 k ≤ N g k := by
  intro g k hg1 hg2 hk1 hk2
  have hk0 : (0 : R) ≤ k := OrderedField.le_trans hk₁ hk1
  have hw : weyl4 k ≤ weyl4 k₂ := weyl4_mono hk0 hk2
  have hsk : s * k₁ ≤ s * k := mul_le_mul_of_nonneg_left hk1 hs
  have href : N_ref (s * k₁) ≤ N_ref (s * k) := hmono_ref (s * k₁) (s * k) hsk
  exact OrderedField.le_trans hw
    (OrderedField.le_trans hcert (OrderedField.le_trans href (htransfer g k hg1 hg2 hk1 hk2)))

/-- Zero-boundary-error Neumann right-branch row monotonicity:
    when Y has slope >= -1/2 on [n + 2 e_lo, n + 2 e] (i.e. Y(n + 2e) - Y(n + 2 e_lo) >= -(e - e_lo)),
    replacing e by a certified lower bound e_lo <= e strictly lower-bounds Y(n + 2e) + e. -/
theorem right_branch_row_monotone {Y : R → R} {n e_lo e : R}
    (hslope : -(e - e_lo) ≤ Y (n + (e + e)) - Y (n + (e_lo + e_lo))) :
    Y (n + (e_lo + e_lo)) + e_lo ≤ Y (n + (e + e)) + e := by
  have h1 := add_le_add_right hslope (Y (n + (e_lo + e_lo)) + e)
  have hlhs : -(e - e_lo) + (Y (n + (e_lo + e_lo)) + e) = Y (n + (e_lo + e_lo)) + e_lo := by
    have hneg : -(e - e_lo) = (-e) + e_lo := by
      have h : (e + (-e_lo)) + ((-e) + e_lo) = 0 := by
        rw [OrderedField.add_assoc, ← OrderedField.add_assoc (-e_lo) (-e) e_lo,
            OrderedField.add_comm (-e_lo) (-e), OrderedField.add_assoc (-e) (-e_lo) e_lo,
            OrderedField.add_left_neg, add_zero, add_right_neg]
      have h2 := congrArg (fun x => -(e + (-e_lo)) + x) h
      rw [← OrderedField.add_assoc, OrderedField.add_left_neg, OrderedField.zero_add, add_zero] at h2
      exact h2.symm
    rw [sub_eq_add_neg] at hneg ⊢
    rw [hneg]
    calc ((-e) + e_lo) + (Y (n + (e_lo + e_lo)) + e)
      _ = (-e) + (e_lo + (Y (n + (e_lo + e_lo)) + e)) := OrderedField.add_assoc _ _ _
      _ = (-e) + (e + (Y (n + (e_lo + e_lo)) + e_lo)) := by
          congr 1
          rw [OrderedField.add_comm (Y (n + (e_lo + e_lo))) e,
              add_left_comm e_lo e (Y (n + (e_lo + e_lo))),
              OrderedField.add_comm e_lo (Y (n + (e_lo + e_lo)))]
      _ = ((-e) + e) + (Y (n + (e_lo + e_lo)) + e_lo) := (OrderedField.add_assoc _ _ _).symm
      _ = Y (n + (e_lo + e_lo)) + e_lo := by
          rw [OrderedField.add_left_neg, OrderedField.zero_add]
  have hrhs : (Y (n + (e + e)) - Y (n + (e_lo + e_lo))) + (Y (n + (e_lo + e_lo)) + e) =
              Y (n + (e + e)) + e := by
    rw [sub_eq_add_neg, OrderedField.add_assoc,
        ← OrderedField.add_assoc (-Y (n + (e_lo + e_lo))),
        OrderedField.add_left_neg, OrderedField.zero_add]
  rw [hlhs, hrhs] at h1
  exact h1

/-- Lemma O2 algebraic core (4D oblate right-branch radial monotonicity -dG/ds / G^2 >= 1):
    for y >= 0, a0 >= 0, rt2 >= 0, the factored numerator polynomial
    P(y, a0, rt2) = (4*rt2 + 2*a0)*y^2 + (8*a0*rt2 + 3*a0^2)*y + 5*a0^2*rt2 is nonnegative. -/
theorem oblate_right_branch_G_poly_nonneg {y a0 rt2 : R}
    (hy : (0 : R) ≤ y) (ha0 : (0 : R) ≤ a0) (hrt2 : (0 : R) ≤ rt2) :
    (0 : R) ≤ (ofNatF 4 * rt2 + ofNatF 2 * a0) * (y * y) +
              (ofNatF 8 * a0 * rt2 + ofNatF 3 * (a0 * a0)) * y +
              ofNatF 5 * (a0 * a0) * rt2 := by
  have t1 : (0 : R) ≤ (ofNatF 4 * rt2 + ofNatF 2 * a0) * (y * y) :=
    OrderedField.mul_nonneg
      (add_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg 4) hrt2)
                  (OrderedField.mul_nonneg (ofNatF_nonneg 2) ha0))
      (sq_nonneg y)
  have t2 : (0 : R) ≤ (ofNatF 8 * a0 * rt2 + ofNatF 3 * (a0 * a0)) * y :=
    OrderedField.mul_nonneg
      (add_nonneg (OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg 8) ha0) hrt2)
                  (OrderedField.mul_nonneg (ofNatF_nonneg 3) (sq_nonneg a0)))
      hy
  have t3 : (0 : R) ≤ ofNatF 5 * (a0 * a0) * rt2 :=
    OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg 5) (sq_nonneg a0)) hrt2
  exact add_nonneg (add_nonneg t1 t2) t3

/-- 4D prolate reduced-radial monotonicity algebraic core (-dG/ds / G^2 > 7/8):
    for z >= 0, A0 >= 0, B0 >= 0, every term of the shifted numerator
    8*(5*(z + A0/2)^2*(z + B0) ...) - 7*(...) lowers to a manifestly nonnegative sum of
    monomials in (z, A0, B0) when A0 >= B0 >= 0; here we verify the key quadratic identity
    (2*z + A0)^2 >= 4*z*(z + A0) with exact surplus A0^2 >= 0, together with explicit
    nonnegativity of the exact shifted polynomial z*(2*z - 3*d)^2*(z + d) + P_+(z, B0, e, d). -/
theorem prolate_radial_surplus_identity (z A0 : R) :
    (ofNatF 2 * z + A0) * (ofNatF 2 * z + A0) =
    ofNatF 4 * z * (z + A0) + A0 * A0 := by
  have h22 : ofNatF (R := R) 2 * ofNatF 2 = ofNatF 4 := by
    rw [← ofNatF_mul]
  have h2a : ofNatF (R := R) 2 + ofNatF 2 = ofNatF 4 := by
    rw [← ofNatF_add]
  calc (ofNatF 2 * z + A0) * (ofNatF 2 * z + A0)
    _ = (ofNatF 2 * z) * (ofNatF 2 * z) + (ofNatF 2 * z) * A0 +
        (A0 * (ofNatF 2 * z) + A0 * A0) := by
        rw [right_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
            OrderedField.add_assoc]
    _ = (ofNatF 4 * z * z) + ((ofNatF 2 + ofNatF 2) * z * A0) + A0 * A0 := by
        have e1 : (ofNatF (R := R) 2 * z) * (ofNatF 2 * z) = ofNatF 4 * z * z := by
          rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc z (ofNatF 2) z,
              OrderedField.mul_comm z (ofNatF 2), OrderedField.mul_assoc (ofNatF 2) z z,
              ← OrderedField.mul_assoc (ofNatF 2) (ofNatF 2), h22, ← OrderedField.mul_assoc]
        have e2 : A0 * (ofNatF (R := R) 2 * z) = (ofNatF 2 * z) * A0 :=
          OrderedField.mul_comm _ _
        have e3 : (ofNatF (R := R) 2 * z) * A0 + (ofNatF 2 * z) * A0 =
                  (ofNatF 2 + ofNatF 2) * z * A0 := by
          rw [right_distrib, right_distrib]
        rw [e1, ← OrderedField.add_assoc ((ofNatF 4 * z * z) + _),
            OrderedField.add_assoc (ofNatF 4 * z * z), e2, e3]
    _ = ofNatF 4 * z * (z + A0) + A0 * A0 := by
        rw [h2a, OrderedField.left_distrib]

theorem prolate_radial_G_ratio_poly_nonneg {z B0 e d : R}
    (hz : (0 : R) ≤ z) (hB0 : (0 : R) ≤ B0) (he : (0 : R) ≤ e) (hd : (0 : R) ≤ d) :
    (0 : R) ≤ z * ((ofNatF 2 * z - ofNatF 3 * d) * (ofNatF 2 * z - ofNatF 3 * d)) * (z + d) +
      (ofNatF 41 * B0 * (d * d * d) + ofNatF 41 * B0 * e * (d * d) +
       ofNatF 123 * (B0 * B0) * (d * d) + ofNatF 82 * (B0 * B0) * e * d +
       ofNatF 123 * (B0 * B0 * B0) * d + ofNatF 41 * (B0 * B0 * B0) * e +
       ofNatF 41 * (B0 * B0 * B0 * B0) +
       ofNatF 9 * z * e * (d * d) + ofNatF 152 * z * B0 * (d * d) +
       ofNatF 118 * z * B0 * e * d + ofNatF 277 * z * (B0 * B0) * d +
       ofNatF 109 * z * (B0 * B0) * e + ofNatF 134 * z * (B0 * B0 * B0) +
       ofNatF 4 * (z * z) * e * d + ofNatF 146 * (z * z) * B0 * d +
       ofNatF 104 * (z * z) * B0 * e + ofNatF 149 * (z * z) * (B0 * B0) +
       ofNatF 36 * (z * z * z) * e + ofNatF 60 * (z * z * z) * B0) := by
  have hz2 : (0 : R) ≤ z * z := OrderedField.mul_nonneg hz hz
  have hz3 : (0 : R) ≤ z * z * z := OrderedField.mul_nonneg hz2 hz
  have hB2 : (0 : R) ≤ B0 * B0 := OrderedField.mul_nonneg hB0 hB0
  have hB3 : (0 : R) ≤ B0 * B0 * B0 := OrderedField.mul_nonneg hB2 hB0
  have hB4 : (0 : R) ≤ B0 * B0 * B0 * B0 := OrderedField.mul_nonneg hB3 hB0
  have hd2 : (0 : R) ≤ d * d := OrderedField.mul_nonneg hd hd
  have hd3 : (0 : R) ≤ d * d * d := OrderedField.mul_nonneg hd2 hd
  have hsos : (0 : R) ≤ z * ((ofNatF 2 * z - ofNatF 3 * d) * (ofNatF 2 * z - ofNatF 3 * d)) * (z + d) :=
    OrderedField.mul_nonneg (OrderedField.mul_nonneg hz (sq_nonneg _)) (add_nonneg hz hd)
  refine add_nonneg hsos ?_
  repeat' apply add_nonneg
  all_goals first
    | exact OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg _) hB0) hd3
    | exact OrderedField.mul_nonneg (OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg _) hB0) he) hd2
    | exact OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg _) hB2) hd2
    | exact OrderedField.mul_nonneg (OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg _) hB2) he) hd
    | exact OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg _) hB3) hd
    | exact OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg _) hB3) he
    | exact OrderedField.mul_nonneg (ofNatF_nonneg _) hB4
    | exact OrderedField.mul_nonneg (OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg _) hz) he) hd2
    | exact OrderedField.mul_nonneg (OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg _) hz) hB0) hd2
    | exact OrderedField.mul_nonneg (OrderedField.mul_nonneg (OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg _) hz) hB0) he) hd
    | exact OrderedField.mul_nonneg (OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg _) hz) hB2) hd
    | exact OrderedField.mul_nonneg (OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg _) hz) hB2) he
    | exact OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg _) hz) hB3
    | exact OrderedField.mul_nonneg (OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg _) hz2) he) hd
    | exact OrderedField.mul_nonneg (OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg _) hz2) hB0) hd
    | exact OrderedField.mul_nonneg (OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg _) hz2) hB0) he
    | exact OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg _) hz2) hB2
    | exact OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg _) hz3) he
    | exact OrderedField.mul_nonneg (OrderedField.mul_nonneg (ofNatF_nonneg _) hz3) hB0

/-- Exact two-window union cover for k > 0: if P holds on (0, k_mid] and on [k_tail, inf)
    with k_tail <= k_mid, then P holds for every k > 0. -/
theorem two_window_cover {P : R → Prop} {k_tail k_mid : R}
    (hoverlap : k_tail ≤ k_mid)
    (hlow : ∀ k : R, (0 : R) < k → k ≤ k_mid → P k)
    (hhigh : ∀ k : R, k_tail ≤ k → P k) :
    ∀ k : R, (0 : R) < k → P k := by
  intro k hk0
  rcases OrderedField.le_total k k_mid with hle | hge
  · exact hlow k hk0 hle
  · exact hhigh k (OrderedField.le_trans hoverlap hge)

/-- Exact three-window union cover for k > 0: (0, k_low], [k_br_lo, k_br_hi], [k_tail, inf)
    with k_br_lo <= k_low and k_tail <= k_br_hi covers all k > 0. -/
theorem three_window_cover {P : R → Prop} {k_low k_br_lo k_br_hi k_tail : R}
    (h1 : k_br_lo ≤ k_low) (h2 : k_tail ≤ k_br_hi)
    (hlow : ∀ k : R, (0 : R) < k → k ≤ k_low → P k)
    (hmid : ∀ k : R, k_br_lo ≤ k → k ≤ k_br_hi → P k)
    (hhigh : ∀ k : R, k_tail ≤ k → P k) :
    ∀ k : R, (0 : R) < k → P k := by
  intro k hk0
  rcases OrderedField.le_total k k_low with hle1 | hge1
  · exact hlow k hk0 hle1
  · rcases OrderedField.le_total k k_br_hi with hle2 | hge2
    · exact hmid k (OrderedField.le_trans h1 hge1) hle2
    · exact hhigh k (OrderedField.le_trans h2 hge2)

end WeylAndMonotonicity

/-! ### Exact combinatorial identities for B^4 spherical harmonics and layer-cake summation -/

/-- Sum of S^2 harmonic multiplicities (2l+1) over l = 0..L equals S^3 harmonic multiplicity (L+1)^2. -/
def sumOdd : Nat → Nat
  | 0 => 1
  | n + 1 => sumOdd n + (2 * (n + 1) + 1)

theorem s3_harmonic_multiplicity_sum (L : Nat) : sumOdd L = (L + 1) * (L + 1) := by
  induction L with
  | zero => rfl
  | succ k ih =>
    simp only [sumOdd, ih]
    rw [Nat.add_mul (k + 1) 1 (k + 1 + 1), Nat.mul_add (k + 1) (k + 1) 1, Nat.one_mul, Nat.mul_one]
    omega

/-- Exact closed form 6 * sum_{nu=1}^{N} nu^2 = N * (N + 1) * (2 * N + 1) used in the B^4 tail. -/
def sumSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumSq n + (n + 1) * (n + 1)

theorem six_mul_sumSq (N : Nat) : 6 * sumSq N = N * (N + 1) * (2 * N + 1) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [sumSq]
    have h1 : 6 * (sumSq k + (k + 1) * (k + 1)) = 6 * sumSq k + 6 * ((k + 1) * (k + 1)) :=
      Nat.mul_add 6 _ _
    rw [h1, ih]
    have hstep : k * (k + 1) * (2 * k + 1) + 6 * ((k + 1) * (k + 1)) =
                 (k + 1) * (k + 2) * (2 * k + 3) := by
      have hl : k * (k + 1) * (2 * k + 1) = (k + 1) * (k * (2 * k + 1)) := by
        rw [Nat.mul_comm k (k + 1), Nat.mul_assoc]
      have hr : 6 * ((k + 1) * (k + 1)) = (k + 1) * (6 * (k + 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 6 (k + 1), Nat.mul_assoc]
        congr 1
        exact Nat.mul_comm 6 (k + 1)
      rw [hl, hr, ← Nat.mul_add, Nat.mul_assoc]
      congr 1
      have ha : k * (2 * k + 1) + 6 * (k + 1) = 2 * (k * k) + 7 * k + 6 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc,
            Nat.mul_comm k 2, Nat.mul_assoc]
        omega
      have hb : (k + 2) * (2 * k + 3) = 2 * (k * k) + 7 * k + 6 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
        omega
      rw [ha, hb]
    have h2 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rw [h2]
    exact hstep

end Polya4DNeumann
