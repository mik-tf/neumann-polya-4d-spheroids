/-
  AxiomsCheck.lean
  Prints the exact axiom footprint of every main theorem in Polya4DNeumann.
  Expected: standard Lean 4 axioms only (propext, Quot.sound, Classical.choice) or empty;
  zero sorryAx, zero Lean.ofReduceBool (native_decide), zero custom axioms.
-/
import Polya4DNeumann

#print axioms Polya4DNeumann.weyl4_mono
#print axioms Polya4DNeumann.adaptive_kmarch_step
#print axioms Polya4DNeumann.trivial_lowk_weyl_le_one
#print axioms Polya4DNeumann.trivial_lowk_closure
#print axioms Polya4DNeumann.inscribed_strip_closure
#print axioms Polya4DNeumann.cell_lemma_step
#print axioms Polya4DNeumann.right_branch_row_monotone
#print axioms Polya4DNeumann.oblate_right_branch_G_poly_nonneg
#print axioms Polya4DNeumann.prolate_radial_surplus_identity
#print axioms Polya4DNeumann.prolate_radial_G_ratio_poly_nonneg
#print axioms Polya4DNeumann.two_window_cover
#print axioms Polya4DNeumann.three_window_cover
#print axioms Polya4DNeumann.s3_harmonic_multiplicity_sum
#print axioms Polya4DNeumann.six_mul_sumSq
#print axioms Polya4DNeumann.prolate_seam_count
#print axioms Polya4DNeumann.oblate_seam_count
#print axioms Polya4DNeumann.prolate_seam_cover_ok
#print axioms Polya4DNeumann.oblate_seam_cover_ok
#print axioms Polya4DNeumann.prolate_tail_peak_le_475
#print axioms Polya4DNeumann.oblate_tail_peak_le_1050
#print axioms Polya4DNeumann.cert_manifest_count
#print axioms Polya4DNeumann.cert_manifest_all_ok
#print axioms Polya4DNeumann.polya_4d_prolate_neumann_master
#print axioms Polya4DNeumann.polya_4d_oblate_neumann_master
#print axioms Polya4DNeumann.polya_4d_all_spheroids_neumann_master
#print axioms Polya4DNeumann.concrete_rat_consistency_witness
