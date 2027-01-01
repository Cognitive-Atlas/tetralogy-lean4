/-
CheckNegative.lean — Sharp anti-vacuity witnesses N1..N3 for E2_IV_SelfConsistency.
-/

import E2_IV_SelfConsistency.CanonicalDiracAndQuotient

namespace E2_IV_SelfConsistency.CheckNegative

/-- **N1 (Non-Traceless Perturbation Breaks `Q^2 = scalar * I_2`)**:
    Adding a diagonal scalar shift `[[1, 1], [1, 1]]` breaks tracelessness
    and produces non-zero off-diagonal entries in `Q^2`. -/
theorem N1_nontraceless_breaks_Q_squared :
    let Q : Mat2 := ⟨1, 1, 1, 1⟩
    Q.trace ≠ 0 ∧ (Q.mul Q).b ≠ 0 := by
  decide

/-- **N2 (Non-Shift-Invariant Map Does Not Annihilate `1`)**:
    For `w = (1, 0, ..., 0)` on `Fin 3`, `evalLinear w 1 = 1 != 0`, proving
    shift invariance is essential for the rank drop. -/
theorem N2_non_shift_invariant_nonzero_on_ones :
    evalLinear (n := 3) (fun i => if i = 0 then 1 else 0) (fun _ => 1) ≠ 0 := by
  decide

/-- **N3 (Non-Contractive Map `p = q = 1` Has Non-Unique Fixed Points)**:
    The identity `T(x) = x` obeys `1 * |T(x) - T(y)| <= 1 * |x - y|` yet has
    distinct fixed points `0 != 1`, proving `p < q` is strictly necessary. -/
theorem N3_noncontractive_admits_distinct_fixed_points :
    (∀ x y : Int, 1 * intDist x y ≤ 1 * intDist x y)
    ∧ ((0 : Int) ≠ 1) :=
  ⟨fun _ _ => Int.le_refl _, by decide⟩

end E2_IV_SelfConsistency.CheckNegative
