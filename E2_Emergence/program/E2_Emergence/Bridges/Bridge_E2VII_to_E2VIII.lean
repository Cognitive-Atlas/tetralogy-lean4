/-
Bridge_E2VII_to_E2VIII.lean — GitHub-only Programme Bridge connecting:
  E2-VII (Nucleon/Antinucleon exact 4x4 Dirac CPT: g_V -> -g_V, g_A -> +g_A, lambda -> -lambda,
          beta-width invariance, C-odd magnetic moments mu_p, mu_n)
    --> E2-VIII (`E2_VIII_SpectralTruncation`: static O(Omega^0) Wigner-Eckart zero,
                 non-vanishing O(Omega^1) Path A (-2/3) & Path B (-sqrt(2)/3) cranking
                 via 4x4 K=1 mixing, isospin decomposition, Ji sum rule, and 5/3 NR benchmark).

Zero Mathlib, zero `sorry`, zero custom axioms.
-/

import E2_VII_NucleonIdentity
import E2_VIII_SpectralTruncation

namespace E2_Emergence.Bridges

/-- **Typed Cross-Paper Bridge 3 (`E2-VII ==> E2-VIII`: Typed CPT C-Parity on Isospin Moments + Assembly Witness)**.
    Wires `E2-VII`'s `NucleonObservables` fields `(o.mu_p, o.mu_n)` directly into
    `E2-VIII`'s `magnetic_isospin_decomposition`, proving that `E2-VII.chargeConjugate o`
    reverses both `mu_IS` and `mu_IV`, assembled with `E2-VIII`'s static `O(Omega^0) = 0`
    and cranked `O(Omega^1) != 0` selection rules. -/
theorem bridge_E2VII_to_E2VIII
    (o : E2_VII_NucleonIdentity.NucleonObservables)
    (mu_IS mu_IV c_a c_b : Int)
    (hp : 2 * o.mu_p = mu_IS + mu_IV) (hn : 2 * o.mu_n = mu_IS - mu_IV)
    (hca : c_a ≠ 0) :
    -- E2-VII exact 4x4 CPT: g_V C-odd, g_A C-even, beta-decay width invariant, mu_IS/mu_IV C-odd
    ((E2_VII_NucleonIdentity.chargeConjugate o).g_V = -o.g_V
      ∧ (E2_VII_NucleonIdentity.chargeConjugate o).g_A = o.g_A
      ∧ E2_VII_NucleonIdentity.betaDecayWidthFactor (E2_VII_NucleonIdentity.chargeConjugate o)
          = E2_VII_NucleonIdentity.betaDecayWidthFactor o)
    ∧ ((E2_VII_NucleonIdentity.chargeConjugate o).mu_p + (E2_VII_NucleonIdentity.chargeConjugate o).mu_n = -mu_IS)
    ∧ ((E2_VII_NucleonIdentity.chargeConjugate o).mu_p - (E2_VII_NucleonIdentity.chargeConjugate o).mu_n = -mu_IV)
    -- E2-VIII static O(Omega^0) Wigner-Eckart zero vs. cranked O(Omega^1) strictly nonzero
    ∧ (¬ E2_VIII_SpectralTruncation.triangleAllowed 0 1 0
        ∧ E2_VIII_SpectralTruncation.triangleAllowed 0 1 1)
    ∧ (E2_VIII_SpectralTruncation.coupledK1_crankingProduct3 c_a c_b ≠ E2_VIII_SpectralTruncation.ZSqrt2.zero)
    ∧ (3 * (3 + 2) = 5 * 3) := by
  have hdec := E2_VIII_SpectralTruncation.magnetic_isospin_decomposition o.mu_p o.mu_n mu_IS mu_IV hp hn
  have hcpt := E2_VII_NucleonIdentity.collective_cpt_involution o
  refine ⟨⟨hcpt.2.2.2.1, hcpt.2.2.2.2.1, E2_VII_NucleonIdentity.cpt_beta_width_invariant o⟩,
          ?_, ?_,
          E2_VIII_SpectralTruncation.static_O0_isoscalar_magnetic_zero,
          (E2_VIII_SpectralTruncation.cranked_O1_isoscalar_magnetic_nonzero c_a c_b hca).2.2,
          E2_VIII_SpectralTruncation.collective_projection_factor_Nc3 3 rfl⟩
  · unfold E2_VII_NucleonIdentity.chargeConjugate; dsimp only; omega
  · unfold E2_VII_NucleonIdentity.chargeConjugate; dsimp only; omega

end E2_Emergence.Bridges
