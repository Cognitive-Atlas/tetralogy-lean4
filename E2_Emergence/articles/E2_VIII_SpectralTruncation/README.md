# Lean 4 Verification Archive — Spectral Truncation Anatomy of the Heat Kernel: From One-Body Projections to Multi-Body Spectral Content

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

Self-contained formal verification of the static vs. cranked isoscalar magnetic selection rules, angular momentum sum rule, isospin decompositions, and proper-time scale ordering:
- `IsoscalarMagneticZero.lean`: Exact Wigner–Eckart grand-spin triangle selection proof that static `O(Omega^0)` `<K = 0 || T^(1) || K = 0> = 0` identically while `K = 0 <-> K = 1` is allowed; exact `Z[sqrt(2)]` proofs that BOTH `O(Omega^1)` magnetic channels Path A (`kappa = -1`, coeff `-2/3`, `tau_z(a) = -1`) and Path B (`kappa = +2`, coeff `-sqrt(2)/3`, `tau_z(b) = 0`) are strictly non-zero and that `4 x 4` `K = 1` mixing (`c_a != 0`) yields strictly non-zero cranked `mu_IS^(crank) != 0`; Ji angular momentum sum rule `2 J_z = DeltaSigma + 2 L_z`, isospin magnetic decomposition, large-`N_c` factor `5/3`, and 3-cluster proper-time scale ladder.
- `CheckNegative.lean`: Anti-triviality negative controls (`N1..N3`).
- `CheckAxioms.lean`: `#print axioms` audit across every public theorem.

## Verification

```bash
lake build E2_VIII_SpectralTruncation E2_VIII_SpectralTruncation.CheckAxioms
```
