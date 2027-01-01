# Lean 4 Verification Archive — A Solitonic Architecture for de Broglie's Double Solution: The Self-Consistent Soliton as Physical u-Wave

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

Self-contained formal verification of the finite algebraic, Lorentz-boost, Laurent Derrick–virial, Tolman–von Laue momentum, and charge-threshold pigeonhole skeletons (distinct from continuum PDE existence proofs; `5` modules, `471` non-blank lines, `21` audited theorems, `0` custom axioms):
- `E1_VI_DoubleSolution.lean`: Root aggregator module importing the complete proof suite.
- `PhaseHarmony.lean`: Exact Lorentz-boosted internal clock (`BoostedClock`), exact proof of de Broglie's Phase Harmony identity along the core worldline `x = v t` (`theta_core(t) = -(omega_0 / gamma) t`, Proposition 3 Claim 2), exact velocity product `v * v_phi = c^2` and superluminal phase velocity `v_phi > c`, exact relativistic de Broglie dispersion `omega_dB^2 - c^2 k_dB^2 = omega_0^2` (Theorem 1(1)), and strict exponential localization decay parameter `m_0^2 - omega_0^2 > 0` for bound solitons `0 < omega_0 < m_0` (Eq. 5).
- `TolmanVonLaue.lean`: Exact three-part Belinfante boosted momentum decomposition `P_boost = P_clock + P_spinor_stress + P_von_laue` (Proposition 4(2)), sharp equivalence `P_boost = gamma M_sol v <-> S_1 = 0` proving Tolman–von Laue pressure balance is necessary and sufficient for exact inertial momentum transport, exact centroid velocity identity `P_boost c^2 / E_boost = v`, Tolman–von Laue causality bound (`tolman_von_laue_causality_bound`), weak-binding clock/inertial mass reconciliation (`P_spinor_stress = 0 <-> M_sol = Q m_clock`), algebraic Lorentzian-ansatz regularity bound (`nodeless_core_regularity_finite`), formal Laurent spatial-scaling derivative `derivAtOne` establishing the exact equivalence `soliton_derrick_stationarity_equiv_virial` (`dL/dlambda|_{lambda=1} = 0 <-> 3(E_stat - omega_0 Q) = K_1 + 2K_2 + 4K_4 - 2E_elec`, Proposition 4(1), Criterion 5), bound-branch virial mass deficit (`bound_branch_virial_mass_deficit`), exact collective center-of-mass phase harmony (`collective_cm_phase_harmony_exact`), charge-threshold pigeonhole bound (`no_splitting_single_soliton_window`), antisymmetric Pauli nodal-wall identity, and discrete coarse-graining H-contraction.
- `CheckNegative.lean`: Anti-triviality and sharpness witnesses (`N1..N3`), including nonzero stress violation of inertial momentum (`N1`), the relativistic Soler spinor-boost share (`N2`), and Galilean dispersion failure (`N3`).
- `CheckAxioms.lean`: `#print axioms` audit across every theorem (`21` theorems).

## Verification

```bash
lake build E1_VI_DoubleSolution E1_VI_DoubleSolution.CheckAxioms
```
