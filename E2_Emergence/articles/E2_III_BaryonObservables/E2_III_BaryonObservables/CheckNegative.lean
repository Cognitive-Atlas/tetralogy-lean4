/-
CheckNegative.lean — Sharp anti-vacuity witnesses N1..N3 for E2_III_BaryonObservables.
-/

import E2_III_BaryonObservables.GilkeyAndBogomolny

namespace E2_III_BaryonObservables.CheckNegative

/-- **N1 (Exact Saturation Witness at `(a = 1, s = 1)`)**:
    Shows the constant `6` in `faddeev_bogomolny_lower_bound` is sharp and cannot
    be increased to `7`. -/
theorem N1_bogomolny_constant_six_is_sharp :
    skyrmeIntegrand 1 1 = 6 * 1 * (1 * 1)
    ∧ ¬(7 * 1 * (1 * 1) ≤ skyrmeIntegrand 1 1) := by
  unfold skyrmeIntegrand; omega

/-- **N2 (Strict Deficit When `s = 0`, `a != 0`)**:
    On a flat/asymptotic tail (`s = 0`, `a = 2`), the Bogomolny bound is strictly
    non-saturated (`skyrmeIntegrand 2 0 = 4 > 0`). -/
theorem N2_non_saturated_tail :
    6 * 2 * (0 * 0) < skyrmeIntegrand 2 0 := by
  unfold skyrmeIntegrand; omega

/-- **N3 (Concrete 6-Channel Cutoff `K_max = 5 -> 36` States)**:
    Verifies the `K = 0..5` truncation count (`36` grand-spin states) used in E2-III's
    Pure-CQSM cranking calculation (and strictly distinguishes `K_max = 5` from `K_max = 4`). -/
theorem N3_grand_spin_K5_count :
    grandSpinCumul 5 = 36 ∧ grandSpinCumul 5 ≠ grandSpinCumul 4 := by
  decide

end E2_III_BaryonObservables.CheckNegative
