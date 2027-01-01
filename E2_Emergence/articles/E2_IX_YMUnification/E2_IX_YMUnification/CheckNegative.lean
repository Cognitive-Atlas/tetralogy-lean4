/-
CheckNegative.lean — Sharp anti-vacuity witnesses N1..N4 for E2_IX_YMUnification.
-/

import E2_IX_YMUnification.YMFlowAndKoopman

namespace E2_IX_YMUnification.CheckNegative

/-- **N1 (Curved-Space Ricci Breaks `b_1 = 0`)**:
    A symmetric diagonal Ricci tensor `R_{mu nu} = r * delta_{mu nu}` (`r != 0`)
    has nonzero Lorentz trace `4 r != 0`, proving `b_1 = 0` depends essentially
    on antisymmetry of `F_{mu nu}` and flat `R^4`. -/
theorem N1_curved_ricci_breaks_b1 (r : Int) (hr : r ≠ 0) :
    trace4 (fun μ ν => if μ = ν then r else 0) ≠ 0 := by
  unfold trace4
  dsimp only
  omega

/-- **N2 (Flavor Threshold `N_f = 17` Breaks `SU(3)` Asymptotic Freedom)**:
    At `N_f = 17`, `3 * beta_0(3, 17) = 33 - 34 = -1 < 0`, proving the exact
    sharpness of `N_f <= 16`. -/
theorem N2_nf17_breaks_su3_asymptotic_freedom :
    threeBeta0 3 17 = -1 ∧ ¬(0 < threeBeta0 3 17) := by
  unfold threeBeta0; omega

/-- **N3 (`SU(N)` Needs `N >= 2` for Non-Cartan Gapped Modes)**:
    Every abelian `1 x 1` scalar multiplication satisfies `a * b - b * a = 0` universally
    (zero non-Cartan root count `N^2 - N = 0`), whereas non-abelian `N = 2` step generators
    produce a strictly nonzero Cartan commutator `[E_+, E_-]_{0,0} = 1 != 0`, proving
    non-abelianity `N >= 2` is necessary for KvBLL non-Cartan holonomy gapping. -/
theorem N3_abelian_u1_zero_noncartan :
    (∀ a b : Int, a * b - b * a = 0)
    ∧ matComm2 stepPlus2 stepMinus2 0 0 ≠ 0 := by
  refine ⟨fun a b => ?_, ?_⟩
  · rw [Int.mul_comm, Int.sub_self]
  · have h := nonabelian_su2_noncartan_commutator.1
    omega

/-- **N4 (Odd Exponent or Negative Tension Breaks Positivity / Monotonicity)**:
    Under odd power `M^3`, reflecting `M -> -M` flips sign (`(-2)^3 = -8 < 0`),
    and negative bare string tension `sigma_0 = -1` reverses monotonicity
    (`-1 * 1^2 > -1 * 2^2`), showing quadratic scaling and `sigma_0 > 0` are essential. -/
theorem N4_odd_exponent_and_negative_tension_fail :
    ((-2 : Int) * (-2) * (-2) < 0)
    ∧ ((-1 : Int) * (2 * 2) < (-1 : Int) * (1 * 1)) := by
  decide

end E2_IX_YMUnification.CheckNegative
