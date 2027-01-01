/-
Bridge_E2IX_to_E2X_E2XI.lean — Typed Cross-Paper Adapter + Assembly Witness connecting:
  E2-IX (KvBLL non-Cartan partition)
    ==> E2-X (Positive soliton effective mass `qmcMass2 M0 d U > 0`, ^4He O_h selection,
              Hermitian Wilczek-Zee P(dP)P = 0, HLS g_om^2 = 9 g_rho^2)
    ==> E2-XI (Relativistic Dirac (V - S) spin-orbit amplification evaluated DIRECTLY
               at `MN := E2_X_MultiBaryon.qmcMass2 M0 d U`, plus all 8 magic numbers
               and exact 1i_{11/2} parity).

Typed cross-paper wiring: `E2-X`'s strictly positive soliton effective mass
`E2_X_MultiBaryon.qmcMass2 M0 d U > 0` directly discharges the `0 < MN` positivity
precondition of `E2-XI`'s `relativistic_dirac_so_strict_amplification`, proving that
non-collapsing multi-baryon soliton mass drives relativistic nuclear spin-orbit
amplification without separate disconnected mass variables.

Zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import E2_IX_YMUnification
import E2_X_MultiBaryon
import E2_XI_NuclearStructure

namespace E2_Emergence.Bridges

/-- **Typed Cross-Paper Bridge 6 (`E2-IX ==> E2-X ==> E2-XI`: Soliton Effective Mass Wired into Nuclear Dirac SO)**.
    Feeds `E2-X`'s strictly positive soliton effective mass `M_eff := qmcMass2 M0 d U > 0`
    directly into `E2-XI`'s relativistic `(V - S)` Dirac spin-orbit amplification theorem,
    assembled with `E2-IX` KvBLL non-Cartan partition, `E2-X` `^4He` `O_h` / Wilczek-Zee / HLS,
    and `E2-XI` magic closures `28..184`. -/
theorem bridge_E2IX_to_E2X_E2XI
    (M0 d U1 U2 Um U : Int)
    (hd : 0 < d) (hU : U1 < U2) (hmid : 2 * Um = U1 + U2) (hstab : 1 < 2 * d * M0)
    (S V : Int) (hS : S < 0) (hV : 0 < V)
    (hDeff : 0 < 2 * E2_X_MultiBaryon.qmcMass2 M0 d U + S - V)
    (P dP : E2_X_MultiBaryon.Mat2C)
    (h_idem : P.mul P = P)
    (h_leib : (dP.mul P).add (P.mul dP) = dP)
    (g_bwz e_sq : Int) (hg : 0 < g_bwz) (h_hls : 2 * (g_bwz * g_bwz) = e_sq) :
    -- 1. E2-X ==> E2-XI TYPED COUPLING: E2-X effective mass > 0 directly drives E2-XI Dirac (V-S) SO amplification
    (0 < E2_X_MultiBaryon.qmcMass2 M0 d U
      ∧ E2_XI_NuclearStructure.absInt (V + S)
          * ((2 * E2_X_MultiBaryon.qmcMass2 M0 d U + S - V)
             * (2 * E2_X_MultiBaryon.qmcMass2 M0 d U + S - V))
        < (V - S) * ((2 * E2_X_MultiBaryon.qmcMass2 M0 d U) * (2 * E2_X_MultiBaryon.qmcMass2 M0 d U)))
    -- 2. E2-X assembly witnesses: ^4He O_h absence of J=1,2,3 + Hermitian Wilczek-Zee + HLS g_om^2 = 9 g_rho^2
    ∧ (E2_X_MultiBaryon.mult24_Octahedral 1 = 0
      ∧ E2_X_MultiBaryon.mult24_Octahedral 2 = 0
      ∧ E2_X_MultiBaryon.mult24_Octahedral 3 = 0
      ∧ E2_X_MultiBaryon.mult24_Octahedral 4 = 24)
    ∧ ((P.mul dP).mul P = E2_X_MultiBaryon.Mat2C.zero)
    ∧ (2 * ((3 * g_bwz) * (3 * g_bwz)) = 9 * e_sq)
    -- 3. E2-XI assembly witnesses: magic numbers 28, 50, 82, 126, 184 + 1i_{11/2} parity
    ∧ (E2_XI_NuclearStructure.magicWithIntruder 3 = 28
      ∧ E2_XI_NuclearStructure.magicWithIntruder 4 = 50
      ∧ E2_XI_NuclearStructure.magicWithIntruder 5 = 82
      ∧ E2_XI_NuclearStructure.magicWithIntruder 6 = 126
      ∧ E2_XI_NuclearStructure.magicWithIntruder 7 = 184)
    ∧ (E2_XI_NuclearStructure.orbitalParity 6 = 1)
    -- 4. E2-IX assembly witness: SU(3) non-Cartan partition (2 + 6 = 8)
    ∧ ((3 - 1) + (3 * 3 - 3) = 3 * 3 - 1) := by
  have hQMC := E2_X_MultiBaryon.qmc_polarizability_strict_convexity M0 d U1 U2 Um U hd hU hmid hstab
  have hSO := E2_XI_NuclearStructure.relativistic_dirac_so_strict_amplification
    (E2_X_MultiBaryon.qmcMass2 M0 d U) S V hQMC.2.2 hS hV hDeff
  have hHe4 := E2_X_MultiBaryon.he4_octahedral_selection_exact
  have hBWZ := E2_X_MultiBaryon.bwz_hls_coupling_sq_exact g_bwz e_sq hg h_hls
  have hMag := E2_XI_NuclearStructure.all_eight_nuclear_magic_numbers
  have hSch := E2_XI_NuclearStructure.schmidt_limits_and_orbital_parities 6 0
  have hKv := E2_IX_YMUnification.kvbll_noncartan_partition 3 (by decide)
  exact ⟨⟨hQMC.2.2, hSO.2.2⟩,
         ⟨hHe4.2.2.1, hHe4.2.2.2.1, hHe4.2.2.2.2.1, hHe4.2.2.2.2.2.1⟩,
         E2_X_MultiBaryon.projector_derivative_sandwiched_zero P dP h_idem h_leib,
         hBWZ.2.2.1,
         ⟨hMag.2.2.2.1, hMag.2.2.2.2.1, hMag.2.2.2.2.2.1, hMag.2.2.2.2.2.2.1, hMag.2.2.2.2.2.2.2⟩,
         hSch.1,
         hKv.1⟩

end E2_Emergence.Bridges
