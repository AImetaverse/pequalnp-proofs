import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_147_aux
open Polynomial

noncomputable def u : Polynomial ℤ := -Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22
noncomputable def v : Polynomial ℤ := Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 + Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 + Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21
noncomputable def p : Polynomial ℤ := u ^ 2 - v ^ 2
noncomputable def q : Polynomial ℤ := (3249) * X ^ 0 + (51984) * X ^ 1 + (367880) * X ^ 2 + (1670896) * X ^ 3 + (5646720) * X ^ 4 + (15329584) * X ^ 5 + (34985690) * X ^ 6 + (69133968) * X ^ 7 + (120770346) * X ^ 8 + (189412368) * X ^ 9 + (269857152) * X ^ 10 + (352364880) * X ^ 11 + (424439765) * X ^ 12 + (473750560) * X ^ 13 + (491286876) * X ^ 14 + (473750560) * X ^ 15 + (424439765) * X ^ 16 + (352364880) * X ^ 17 + (269857152) * X ^ 18 + (189412368) * X ^ 19 + (120770346) * X ^ 20 + (69133968) * X ^ 21 + (34985690) * X ^ 22 + (15329584) * X ^ 23 + (5646720) * X ^ 24 + (1670896) * X ^ 25 + (367880) * X ^ 26 + (51984) * X ^ 27 + (3249) * X ^ 28

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem factor : p = (X - 1 : Polynomial ℤ) ^ 16 * q := by
  norm_num [p, u, v, q]
  ring

theorem eval_q : q.eval 1 = 4406856960 := by
  norm_num [q]

theorem conclude : (X - 1 : Polynomial ℤ) ^ 16 ∣ p ∧
    ¬ (X - 1 : Polynomial ℤ) ^ 17 ∣ p := by
  constructor
  · exact ⟨q, factor⟩
  · intro hd
    have ha : (X - 1 : Polynomial ℤ) ≠ 0 := by
      simpa using (Polynomial.X_sub_C_ne_zero (1 : ℤ))
    rw [factor, show (X - 1 : Polynomial ℤ) ^ 17 = (X - 1) ^ 16 * (X - 1) from pow_succ _ 16] at hd
    have hq : (X - 1 : Polynomial ℤ) ∣ q :=
      (mul_dvd_mul_iff_left (pow_ne_zero 16 ha)).mp hd
    obtain ⟨r, hr⟩ := hq
    have hz : q.eval 1 = 0 := by
      rw [hr]
      simp
    rw [eval_q] at hz
    norm_num at hz

end PEqualNP.Outside.L_gct_147_aux

theorem PEqualNP.Outside.L_gct_147 : ((Polynomial.X - 1 : Polynomial ℤ) ^ 16 ∣ (-Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22 : Polynomial ℤ) ^ 2 - (Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 + Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 + Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21 : Polynomial ℤ) ^ 2 ∧ ¬ (Polynomial.X - 1 : Polynomial ℤ) ^ 17 ∣ (-Polynomial.C 57 + Polynomial.C 912 * Polynomial.X ^ 5 - Polynomial.C 969 * Polynomial.X ^ 6 + Polynomial.C 969 * Polynomial.X ^ 16 - Polynomial.C 912 * Polynomial.X ^ 17 + Polynomial.C 57 * Polynomial.X ^ 22 : Polynomial ℤ) ^ 2 - (Polynomial.C 272 * Polynomial.X - Polynomial.C 374 * Polynomial.X ^ 2 + Polynomial.C 646 * Polynomial.X ^ 10 - Polynomial.C 646 * Polynomial.X ^ 12 + Polynomial.C 374 * Polynomial.X ^ 20 - Polynomial.C 272 * Polynomial.X ^ 21 : Polynomial ℤ) ^ 2) := by
  change (Polynomial.X - 1 : Polynomial ℤ) ^ 16 ∣ PEqualNP.Outside.L_gct_147_aux.p ∧ ¬ (Polynomial.X - 1 : Polynomial ℤ) ^ 17 ∣ PEqualNP.Outside.L_gct_147_aux.p
  exact PEqualNP.Outside.L_gct_147_aux.conclude
