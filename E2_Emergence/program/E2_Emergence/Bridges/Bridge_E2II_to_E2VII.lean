/-
Bridge_E2II_to_E2VII.lean — Typed Cross-Paper Adapter connecting:
  E2-II (Emergent chirality: chiral-circle mass gap sigma^2 + pi^2 = D0^2 > 0)
    ==> E2-VII (Unitary radial CPT mirror, All-Orders F-Parity Theorem extended
                to F'', F''', and odd WZW baryon density).

Typed cross-paper wiring: the E2-II chiral-circle coordinates `(sigma, pi)` are
fed directly as the `(cosVal, sinVal)` / `(mCos, mSin)` inputs of E2-VII's
`LocalGradDensity.eval`, `wzwBaryonDensity`, and `H_radial`, proving on the SAME
chiral field that CPT inversion `(sigma, pi) -> (sigma, -pi)` preserves the E2-II
mass gap while flipping the E2-VII WZW charge and satisfying the exact radial CPT
involution.

Zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import E2_II_EmergentChirality
import E2_VII_NucleonIdentity

namespace E2_Emergence.Bridges

/-- **Typed Cross-Paper Bridge 2 (`E2-II ==> E2-VII`: Chiral Circle Wired Directly into CPT & F-Parity)**.
    Feeds the `E2-II` chiral-circle field `(sigma, pi)` (`sigma^2 + pi^2 = D0^2 > 0`)
    directly into `E2-VII`'s all-orders gradient density, WZW baryon density, and
    radial Dirac operator, certifying simultaneously that the CPT-inverted antisoliton
    `(sigma, -pi)` preserves the `E2-II` mass gap identically while obeying all
    `E2-VII` parity and unitary CPT mirror laws on the exact same field. -/
theorem bridge_E2II_to_E2VII
    (sigma pi D0 : Int) (hD0 : 0 < D0) (h_circle : sigma * sigma + pi * pi = D0 * D0)
    (expr : E2_VII_NucleonIdentity.LocalGradDensity) (d1F d2F d3F : Int) :
    -- 1. E2-II chiral circle mass gap preserved identically under CPT inversion pi -> -pi
    (0 < sigma * sigma + (-pi) * (-pi)
      ∧ sigma * sigma + (-pi) * (-pi) = D0 * D0)
    -- 2. E2-VII All-Orders F-Parity evaluated on the SAME E2-II chiral field (sigma, pi)
    ∧ (expr.eval sigma (-pi) (-d1F) (-d2F) (-d3F) = expr.eval sigma pi d1F d2F d3F)
    -- 3. E2-VII WZW baryon density strictly odd on the SAME pion field pi
    ∧ (E2_VII_NucleonIdentity.wzwBaryonDensity (-pi) (-d1F)
        = -E2_VII_NucleonIdentity.wzwBaryonDensity pi d1F)
    -- 4. E2-VII exact radial Dirac CPT mirror involution evaluated at the SAME (sigma, pi)
    ∧ (∀ (cent u v du dv : Int),
        E2_VII_NucleonIdentity.sigma1 (E2_VII_NucleonIdentity.H_radial sigma (-pi) (-cent) v u dv du)
        = let r := E2_VII_NucleonIdentity.H_radial sigma pi cent u v du dv; (-r.1, -r.2)) := by
  have h_inv : sigma * sigma + (-pi) * (-pi) = D0 * D0 := by
    have hneg : (-pi) * (-pi) = pi * pi := Int.neg_mul_neg pi pi
    rw [hneg]
    exact h_circle
  have h_gap_inv : 0 < sigma * sigma + (-pi) * (-pi) :=
    E2_II_EmergentChirality.chiral_circle_gap_strictly_positive sigma (-pi) D0 hD0 h_inv
  exact ⟨⟨h_gap_inv, h_inv⟩,
         E2_VII_NucleonIdentity.all_orders_f_parity_theorem expr sigma pi d1F d2F d3F,
         E2_VII_NucleonIdentity.wzw_baryon_density_odd_under_inversion pi d1F,
         fun cent u v du dv => E2_VII_NucleonIdentity.radial_cpt_mirror_proposition sigma pi cent u v du dv⟩

end E2_Emergence.Bridges
