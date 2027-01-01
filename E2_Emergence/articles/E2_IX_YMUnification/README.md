# Lean 4 Verification Archive — From Yang--Mills Gradient Flow to Chiral Solitons: Koopman Linearization and Multi-Scale Spectral Emergence

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

Self-contained formal verification of the exact Yang–Mills heat-kernel, Koopman semigroup, induced `S^3` curvature, and screened string-tension identities (20 audited theorems/controls):
- `YMFlowAndKoopman.lean`: Lichnerowicz–DeWitt `b_1 = tr_V(R/6 + E) = 0` on flat `R^4` (explicit Gilkey `+E` sign), exact 1-loop `a_4 = 11/12` and `beta_0 = 11 N / 3` (`N_f <= 16` asymptotic freedom for `SU(3)`), contractive Koopman semigroup linearity and homomorphism on strictly nonlinear flows, **non-circular Christoffel derivation** of `R_rr = 2 F'^2`, `R_tt = 2 s^2`, `R_pp = 2 s^2 u^2`, and `R_ind = 6` on pullback `S^3` (cancelling arbitrary `F''` identically), `SU(N)` KvBLL non-Cartan partition, linear secular truncation negativity, and monotonicity of the screened quadratic string tension (`sigma_screened_monotone`).
- `CheckNegative.lean`: Anti-vacuity witnesses (`N1..N4`, including `N4_odd_exponent_and_negative_tension_fail`).
- `CheckAxioms.lean`: `#print axioms` audit across 100% of public theorems and controls (20 declarations).

## Verification

```bash
lake build E2_IX_YMUnification E2_IX_YMUnification.CheckAxioms
```
