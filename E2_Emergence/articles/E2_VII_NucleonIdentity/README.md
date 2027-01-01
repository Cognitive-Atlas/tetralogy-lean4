# Lean 4 Verification Archive — Nucleon and Antinucleon Identity and Asymmetry from Emergent Isorotation: CPT Spectral Anatomy of the Chiral Soliton

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

Self-contained formal verification of the radial CPT spectral mirror, All-Orders `F`-Parity Theorem, and exact `4 x 4` Dirac C-parity on nucleon/antinucleon observables:
- `RadialCPTAndFParity.lean`: Exact unitary radial CPT mirror `sigma_1 H_{-kappa}[-F] sigma_1 = -H_{+kappa}[+F]` and eigenpair isometry (`+eps <-> -eps`), channel-paired CPT spectral invariance, structural induction proof of the All-Orders `F`-Parity Theorem `E_sea^{(2n)}[-F] = E_sea^{(2n)}[+F]` extended to higher-derivative `O(p^6)` invariants `(F'')^2`, `(F''')^2`, `F' F'''`, odd topological WZW baryon density, and exact `4 x 4` Dirac C-parity involution (`M_N, Delta, g_A` C-even; `Q, g_V, mu_p, mu_n, lambda = g_A/g_V` C-odd; beta-decay width `g_V^2 + 3 g_A^2` CPT-invariant).
- `CheckNegative.lean`: Sharpness witnesses (`N1..N3`).
- `CheckAxioms.lean`: `#print axioms` audit across every public theorem.

## Verification

```bash
lake build E2_VII_NucleonIdentity E2_VII_NucleonIdentity.CheckAxioms
```
