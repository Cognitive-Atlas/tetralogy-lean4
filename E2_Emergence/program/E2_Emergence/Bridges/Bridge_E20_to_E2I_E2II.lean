/-
Bridge_E20_to_E2I_E2II.lean — GitHub-only Programme Bridge connecting:
  E2-0 (Dispersive instability, 1D Soler core mass reversal & one-body truncation)
    --> E2-I (Coset spectral emergence: SU(2), SU(3)+GMO, Hopf, B=2 deuteron, B=3 2T)
    --> E2-II (Well vs Kink Callias index separation & radiative O(2)->Z_2 chirality).

Zero Mathlib, zero `sorry`, zero custom axioms.
-/

import E2_0_StructuralStabilization
import E2_I_SpectralEmergence
import E2_II_EmergentChirality

namespace E2_Emergence.Bridges

/-- **Exact Consistency Identity (`E2-0` Eq. 3 == `E2-II` Eq. 5)**:
    The Soler 1D core effective mass defined independently in `E2-0` and `E2-II`
    is identical for all `(m, omega)` and triggers sign reversal strictly below `m/2`. -/
theorem soler_core_mass_exact_parity (m omega : Int) :
    E2_0_StructuralStabilization.solerCoreMass m omega
      = E2_II_EmergentChirality.coreEffectiveMass m omega
    ∧ (E2_0_StructuralStabilization.solerCoreMass m omega < 0 ↔ 2 * omega < m) := by
  refine ⟨rfl, E2_0_StructuralStabilization.soler_1d_sign_reversal_iff m omega⟩

/-- **Bridge 1 (`E2-0 ==> E2-I + E2-II`: Typed Core-Mass Parity + Cross-Article Assembly Witness)**:
    Pairs the exact cross-paper identity `E2-0.solerCoreMass = E2-II.coreEffectiveMass`
    with an assembly witness bundling `E2-0` one-body blindness, `E2-I` GMO & `2T`
    selection, and `E2-II` Callias Well/Kink index separation. -/
theorem bridge_E20_to_E2I_E2II (m omega M0 a b : Int) :
    -- E2-0 <-> E2-II core mass parity
    (E2_0_StructuralStabilization.solerCoreMass m omega
      = E2_II_EmergentChirality.coreEffectiveMass m omega)
    -- E2-0 one-body dynamical blindness witness
    ∧ (E2_0_StructuralStabilization.F_NL_witness ≠ E2_0_StructuralStabilization.F_lin_witness)
    -- E2-I exact universal Gell-Mann-Okubo & B=3 2T selection
    ∧ (2 * (E2_I_SpectralEmergence.gmoMass4 M0 a b 1 1 + E2_I_SpectralEmergence.gmoMass4 M0 a b 1 (-1))
        = 3 * E2_I_SpectralEmergence.gmoMass4 M0 a b 0 0 + E2_I_SpectralEmergence.gmoMass4 M0 a b 2 0)
    ∧ (E2_I_SpectralEmergence.inner2T24 E2_I_SpectralEmergence.chiHalf2T E2_I_SpectralEmergence.chiHalf2T = 24
        ∧ E2_I_SpectralEmergence.inner2T24 E2_I_SpectralEmergence.chiHalf2T E2_I_SpectralEmergence.chiThreeHalves2T = 0)
    -- E2-II Well (index 0) vs Kink (index -1)
    ∧ (E2_II_EmergentChirality.calliasIndex2 1 1 = 0
        ∧ E2_II_EmergentChirality.calliasIndex2 (-1) 1 = -2) := by
  exact ⟨rfl,
         E2_0_StructuralStabilization.kinematic_dynamic_duality_witness.1,
         E2_I_SpectralEmergence.gell_mann_okubo_exact_identity M0 a b,
         ⟨E2_I_SpectralEmergence.triton_2T_multiplicities.1,
          E2_I_SpectralEmergence.triton_2T_multiplicities.2.1⟩,
         ⟨E2_II_EmergentChirality.well_index_zero_vs_kink_index_nonzero.1 1,
          E2_II_EmergentChirality.well_index_zero_vs_kink_index_nonzero.2⟩⟩

end E2_Emergence.Bridges
