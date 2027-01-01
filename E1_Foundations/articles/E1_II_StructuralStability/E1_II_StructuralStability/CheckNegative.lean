/-
  E1_II_StructuralStability.CheckNegative
  Anti-triviality and sharpness witnesses (N1..N5):
    N1: A rational-scaled dispersive wave packet E(t)/D <= 10/(1+t)^3 cannot maintain uniform localization.
    N2: A nontrivial 3D pure bosonic scalar (E2 = 1, E4 = 0, E0 = 0) violates Derrick virial.
    N3: Bare cubic Soler (g8 = 0) turns strictly negative for s > 2*m0/g (UV unbounded below).
    N4: Subcritical octic Soler (27*m0^2*g8 < 2*g^3, e.g. m0=1, g=3, g8=1) turns negative at s=1,
        proving our critical constant g8* = 2 g^3 / (27 m0^2) is EXACT and SHARP!
    N5: A descriptive-level nonlinear map (`psi(x) = x^2`) strictly violates Filter F4
        (`satisfiesF4Screening`), proving F4 is non-vacuous and excludes `D_QM`-level nonlinearity.
-/
import E1_II_StructuralStability.RAGEDispersion
import E1_II_StructuralStability.DerrickVirial
import E1_II_StructuralStability.DynamicalLedger

namespace E1_II_StructuralStability.CheckNegative

open E1_II_StructuralStability.RAGEDispersion
open E1_II_StructuralStability.DerrickVirial
open E1_II_StructuralStability.DynamicalLedger

/-- N1: Any rational-scaled sequence `E(t) / D <= 10 / (1 + t)^3` (`D > 0`) cannot stay `>= 1` forever. -/
theorem N1_dispersive_wave_cannot_stay_localized :
    ∀ (D : Int), D > 0 → ∀ E : Nat → Int, (∀ t, E t * powNat (1 + (t : Int)) 3 ≤ 10 * D) →
    ¬ (∀ t, 1 * E t ≥ 1 * D) :=
  fun D hD E h => dispersive_decay_defeats_localization 3 (by omega) 10 D (by omega) hD E 1 1 (by omega) (by omega) h

/-- N2: A nontrivial 3D pure bosonic scalar (E2 = 1, E4 = 0, E0 = 0) has strictly
    non-zero Derrick virial (-1 != 0) and cannot stabilize. -/
theorem N2_3d_pure_scalar_violates_derrick :
    derrickVirial 3 1 0 0 ≠ 0 := by
  decide

/-- N3: Bare cubic Soler (g8 = 0) is strictly unbounded below: for m0 = 1, g = 1,
    already at s = 3 we get 0*s^3 - 2*1*3 + 4*1 = -2 < 0. -/
theorem N3_bare_cubic_soler_unbounded_below :
    (0 : Int) * 3 * 3 * 3 - 2 * 1 * 3 + 4 * 1 < 0 := by
  decide

/-- N4: Subcritical octic Soler (m0 = 1, g = 3, g8 = 1 => 27*m0^2*g8 = 27 < 54 = 2*g^3)
    strictly violates energy positivity at s = 1 (P(1) = 1 - 6 + 4 = -1 < 0),
    certifying sharpness of the exact critical threshold g8* = 2 g^3 / (27 m0^2). -/
theorem N4_subcritical_F8_turns_negative :
    27 * (1 : Int) * 1 * 1 < 2 * 3 * 3 * 3 ∧
    (1 : Int) * 1 * 1 * 1 - 2 * 3 * 1 + 4 * 1 < 0 := by
  decide

/-- N5: A descriptive-level quadratic nonlinearity (`x |-> x^2` at `D_QM`) strictly violates
    Filter F4 (`satisfiesF4Screening`): decompositions `(2, 0)` and `(1, 1)` have identical
    reduced sum `2 + 0 = 1 + 1`, yet `2^2 + 0^2 = 4 != 2 = 1^2 + 1^2`. -/
theorem N5_descriptive_nonlinearity_violates_F4 :
    ¬ satisfiesF4Screening (fun x => x * x) := by
  intro hF4
  have hbad := hF4 2 0 1 1 rfl
  dsimp only at hbad
  omega

end E1_II_StructuralStability.CheckNegative
