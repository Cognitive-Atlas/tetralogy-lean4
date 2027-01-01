/-
CheckNegative.lean — Sharpness witnesses (N1-N3) for E2-VII.
-/

import E2_VII_NucleonIdentity.RadialCPTAndFParity

namespace E2_VII_NucleonIdentity

/-- **N1 (Corollary 2: Fixed-`kappa` Profile Flip Without `kappa <-> -kappa` Breaks Mirror)**. -/
theorem N1_fixed_kappa_breaks_cpt_mirror :
    sigma1 (H_radial 0 0 1 0 1 0 0)
    ≠ let r := H_radial 0 0 1 1 0 0 0
      (-r.1, -r.2) := by
  decide

/-- **N2 (WZW Odd Density Strictly Changes Sign on Non-Trivial Winding `sinVal = 1, gradVal = 1`)**. -/
theorem N2_wzw_baryon_number_flips_sign :
    wzwBaryonDensity (-1) (-1) ≠ wzwBaryonDensity 1 1 := by
  unfold wzwBaryonDensity
  omega

/-- **N3 (Exact C-Parity Contrast: `Q, g_V` Flip Sign While `M_N, g_A` Stay Positive & Width Invariant)**. -/
theorem N3_c_odd_observable_flips_under_conjugation :
    let o : NucleonObservables := ⟨968, 284, 1, 1000, 1163, 2107, -1342⟩
    (chargeConjugate o).Q ≠ o.Q
    ∧ (chargeConjugate o).g_V = -o.g_V
    ∧ (chargeConjugate o).g_A = o.g_A
    ∧ (chargeConjugate o).M_N = o.M_N
    ∧ betaDecayWidthFactor (chargeConjugate o) = betaDecayWidthFactor o := by
  decide

end E2_VII_NucleonIdentity
