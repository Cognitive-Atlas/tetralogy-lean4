# Lean 4 Verification Archive — Relativistic Leptons, Chiral Generations, and the Unified Atom from Vacuum Yang--Mills Topology

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

Self-contained formal verification of the single-scale lepton double-scissor no-go theorem, two-scale UV chiral escape, Hopfion obstructions, exact magnetic torus quantization, muonic finite-size anticorrelation, and de Broglie phase-harmony kinematics (22 audited theorems/controls):
- `DoubleScissorAndHopfion.lean`: Vorton virial exclusion, general single-scale Breit–Wheeler / pair-threshold double-scissor impossibility, derived two-scale chiral-branch escape (`m_e <= M_max` and `Q^2 R_perp^2 <= 6 eta (hbar c)^2` proved by scale cancellation without hypothesis projection), Wilczek–Zee bosonic even Hopfions, Vakulenko–Kapitansky `Q_H >= 1223` muon obstruction, causal 2-component Dirac dispersion, Koide bounds `1/3 <= Q < 1`, muonic finite-size radius–energy anticorrelation (`muonic_radius_energy_anticorrelation`), de Broglie phase-harmony identity (`deBroglie_phase_harmony_exact`), and Lorentz phase/group velocity identity (`lorentz_vp_vg_exact`).
- `PeterWeylAndTorusFlux.lean`: Exact 16-Weyl unimodular hypercharge `(9/10, 1/10)`, chiral anomaly cancellation, Peter–Weyl coupling ordering, and universal `N x N` 't Hooft torus uniform plaquette quantization.
- `CheckNegative.lean`: Sharpness witnesses (`N1..N5`, including `N4_equal_radii_zero_muonic_shift` and `N5_zero_velocity_breaks_dilation`).
- `CheckAxioms.lean`: `#print axioms` audit across every public theorem and control (22 declarations).

## Verification

```bash
lake build E2_XII_UnifiedAtom E2_XII_UnifiedAtom.CheckAxioms
```
