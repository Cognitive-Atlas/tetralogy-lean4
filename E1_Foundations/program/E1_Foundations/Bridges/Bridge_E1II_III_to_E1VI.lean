/-
Bridge_E1II_III_to_E1VI.lean — Centerpiece GitHub-only Cumulative Programme Bridge:
  E1-II (SSR-certified stabilized soliton -> exact von Laue balance S_1 = 0 & omega_0 > 0)
  + E1-III (A2 exact Lorentz boost B)
    ==> E1-VI (Double Solution: Exact Phase Harmony, v * v_phi = c^2, relativistic
               de Broglie dispersion, exact inertial momentum P_boost = gamma M_sol v,
               exact collective CM phase harmony, and general virial scaling law
               3(E_stat - omega_0 Q) = K_1 + 2 K_2 + 4 K_4 - 2 E_elec — BY TYPED NECESSITY).

Imports ONLY the untouched standalone article packages `E1_II_StructuralStability`,
`E1_III_ProbeAxioms`, and `E1_VI_DoubleSolution`.
Zero Mathlib, zero `sorry`, zero custom axioms.
-/

import E1_II_StructuralStability
import E1_III_ProbeAxioms
import E1_VI_DoubleSolution

namespace E1_Foundations.Bridges

open E1_II_StructuralStability.DynamicalLedger
open E1_III_ProbeAxioms
open E1_VI_DoubleSolution

/-- **Adapter (`E1-II` SSR Soliton + `E1-III` Lorentz Boost -> `E1-VI` BoostedClock)**.
    Plugs the strictly positive internal frequency `sol.omega0` of an SSR-stabilized
    soliton (`E1-II`) directly into an exact subluminal Lorentz boost (`E1-III`)
    to construct a certified `E1_VI_DoubleSolution.BoostedClock`. -/
def ssrBoostToClock (sol : SSRCertifiedSoliton) (B : LorentzBoost) : BoostedClock where
  c := B.c
  v := B.v
  gNum := B.gNum
  gDen := B.gDen
  omega0 := sol.omega0
  hc := B.hc
  hv_lo := B.hv_lo
  hv_hi := B.hv_hi
  hgNum := B.hgNum
  hgDen := B.hgDen
  homega0 := sol.hOmegaPos
  h_gamma := B.h_gamma

/-- **Bridge 5 (Cumulative Double-Solution Necessity Theorem: `E1-II + E1-III ==> E1-VI`)**.
    Given ANY SSR-certified 3D soliton `sol` (whose stability yields `S_1 = 0` via E1-II)
    and ANY exact subluminal Lorentz boost `B` (forced by A2 via E1-III), the Double
    Solution kinematics, inertial transport, and collective CM phase harmony emerge WITHOUT
    ad hoc postulates:
    (1) Exact Phase Harmony along `x = v * t` for all `t`;
    (2) Exact de Broglie velocity product `v * v_phi = c^2`;
    (3) Exact relativistic de Broglie dispersion `omega_dB^2 - c^2 k_dB^2 = omega_0^2`;
    (4) Exact relativistic inertial momentum `P_boost = gamma M_sol v` (because `sol.S1 = 0`
        eliminates the Tolman-von Laue stress obstruction identically);
    (5) Exact Belinfante decomposition `P_boost = P_clock + P_spinor_stress` (zero residual);
    (6) Exact collective center-of-mass phase harmony (`0%` Davisson-Germer discrepancy along `X = v * t`);
    (7) Exact general soliton virial law `3(E_stat - omega_0 Q) = K_1 + 2 K_2 + 4 K_4 - 2 E_elec`
        linking E1-II's virial stability directly to E1-VI's mass-frequency gap and weak-binding limit. -/
theorem bridge_E1II_III_to_E1VI
    (sol : SSRCertifiedSoliton) (B : LorentzBoost)
    (M_sol Q_m_clock : Int) (hv_ne : B.v ≠ 0) :
    let clk := ssrBoostToClock sol B
    (∀ t : Int, clk.gNum * wavePhaseNum clk (clk.v * t) t
        = -(clk.gDen * clk.gDen * clk.c * clk.c * clk.omega0 * t))
    ∧ (clk.v * omegaDBNum clk = (clk.c * clk.c) * kDBNum clk)
    ∧ (omegaDBNum clk * omegaDBNum clk - (clk.c * clk.c) * (kDBNum clk * kDBNum clk)
        = (clk.gDen * clk.c * clk.c * clk.omega0) * (clk.gDen * clk.c * clk.c * clk.omega0))
    ∧ (P_boost_num B.gNum B.v B.c M_sol sol.S1 = B.gNum * B.v * (M_sol * B.c * B.c))
    ∧ (P_boost_num B.gNum B.v B.c M_sol sol.S1
        = P_clock_num B.gNum B.v B.c Q_m_clock
          + P_spinor_stress_num B.gNum B.v B.c M_sol Q_m_clock)
    ∧ (∀ t : Int, B.gNum * (P_boost_num B.gNum B.v B.c M_sol sol.S1 * (B.v * t)
        - (B.gNum * M_sol * B.c * B.c * B.c * B.c) * t)
        = -(B.gDen * B.gDen * B.c * B.c * (M_sol * B.c * B.c) * t))
    ∧ (∀ E_stat omega0_Q K1 K2 K4 E_elec U_int : Int,
        E_stat = K1 + K2 + K4 + E_elec + U_int →
        2 * K1 + K2 - K4 + 5 * E_elec + 3 * (U_int - omega0_Q) = 0 →
        3 * (E_stat - omega0_Q) = K1 + 2 * K2 + 4 * K4 - 2 * E_elec
        ∧ ((K2 = 0 ∧ K4 = 0 ∧ E_elec = 0 ∧ 0 < K1) → omega0_Q < E_stat)
        ∧ (E_stat = omega0_Q ↔ 2 * E_elec = K1 + 2 * K2 + 4 * K4)) := by
  have hS1 : sol.S1 = 0 := ssr_soliton_obeys_von_laue sol
  have h_inert : P_boost_num B.gNum B.v B.c M_sol sol.S1 = B.gNum * B.v * (M_sol * B.c * B.c) :=
    (inertial_momentum_iff_von_laue B.gNum B.v B.c M_sol sol.S1 B.hgNum hv_ne).mpr hS1
  have h_decomp : P_boost_num B.gNum B.v B.c M_sol sol.S1
      = P_clock_num B.gNum B.v B.c Q_m_clock
        + P_spinor_stress_num B.gNum B.v B.c M_sol Q_m_clock := by
    have hfull := tolman_von_laue_momentum_decomposition B.gNum B.v B.c M_sol Q_m_clock sol.S1
    rw [hfull, hS1]
    unfold P_von_laue_num
    grind
  have h_cm : ∀ t : Int, B.gNum * (P_boost_num B.gNum B.v B.c M_sol sol.S1 * (B.v * t)
      - (B.gNum * M_sol * B.c * B.c * B.c * B.c) * t)
      = -(B.gDen * B.gDen * B.c * B.c * (M_sol * B.c * B.c) * t) := by
    intro t
    rw [hS1]
    exact collective_cm_phase_harmony_exact B.gNum B.gDen B.v B.c M_sol t B.h_gamma
  have h_vir : ∀ E_stat omega0_Q K1 K2 K4 E_elec U_int : Int,
      E_stat = K1 + K2 + K4 + E_elec + U_int →
      2 * K1 + K2 - K4 + 5 * E_elec + 3 * (U_int - omega0_Q) = 0 →
      3 * (E_stat - omega0_Q) = K1 + 2 * K2 + 4 * K4 - 2 * E_elec
      ∧ ((K2 = 0 ∧ K4 = 0 ∧ E_elec = 0 ∧ 0 < K1) → omega0_Q < E_stat)
      ∧ (E_stat = omega0_Q ↔ 2 * E_elec = K1 + 2 * K2 + 4 * K4) := by
    intro E_stat omega0_Q K1 K2 K4 E_elec U_int hE hV
    exact general_relativistic_soliton_virial E_stat omega0_Q K1 K2 K4 E_elec U_int hE hV
  exact ⟨exact_phase_harmony (ssrBoostToClock sol B),
         de_broglie_phase_group_velocity_product (ssrBoostToClock sol B),
         de_broglie_relativistic_dispersion (ssrBoostToClock sol B),
         h_inert, h_decomp, h_cm, h_vir⟩

end E1_Foundations.Bridges
