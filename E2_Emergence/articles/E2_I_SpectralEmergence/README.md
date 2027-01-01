# Lean 4 Verification Archive — Spectral Emergence from Topological Solitons: A Unified Equivariant Quantization Framework for Flavor and Isospin Multiplets

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

Self-contained formal verification of the exact equivariant class-1, WZW, Hopf, and Finkelstein–Rubinstein selection rules across Cases 1–6 (`B = 1, 2, 3, 4` and `SU(3)`):
- `CosetSelectionRules.lean`: Exact `B = 1` `SU(2)` Casimir eigenvalues (`3/8`, `15/8`, splitting `M_Delta - M_N = 3/(2 Lambda)`), `SU(3)` WZW zero-triality AND right-hypercharge `Y_R = N_c B / 3 = 1` selection of octet `(1,1)`, decuplet `(3,0)`, and antidecuplet `(0,3)` while rigorously excluding both fundamental `(1,0)` and singlet `(0,0)`, universal exact Gell-Mann–Okubo octet mass relation, Hopf fibration Gell-Mann–Nishijima charge `Q = I_3 + B/2`, `B = 2` deuteron twisted FR selection `(I=0, J=1)`, exact binary tetrahedral `2T` character orthogonality (`|2T| = 24`) for `B = 3` (`^3H/^3He`), and exact chiral octahedral `O -> D_3` character orthogonality (`|O| = 24`) for `B = 4` (`^4He`: unique `I=0, J^P=0^+` ground state, `J=1,2,3` forbidden, first `I=0` excitation `4^+`, and `(I=1, J=2)` selection).
- `CheckNegative.lean`: Sharpness witnesses (`N1..N4`, including `N4_singlet_excluded_by_YR_one`).
- `CheckAxioms.lean`: `#print axioms` audit across every public theorem.

## Verification

```bash
lake build E2_I_SpectralEmergence E2_I_SpectralEmergence.CheckAxioms
```
