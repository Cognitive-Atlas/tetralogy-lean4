# Lean 4 Verification Archive — Emergent chirality from radiative pseudoscalar generation in nonlinear spinor solitons

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

Self-contained formal verification of the mass-reversal threshold, the "Well Is Not a Kink" no-go theorem, and radiative `O(2) -> Z_2` chiral symmetry breaking:
- `WellVsKink.lean`: Exact Soler core effective mass `m_eff(0) = 2 omega - m` and sign-reversal threshold `omega_c = m/2` (Section 3, Eq. (3.2)), Callias index separation (`ind = 0` for even Soler well vs `ind = -1` for odd Ising kink, Section 4 & Section 6, Eq. (6.3)), proof of strict non-normalizability of every `E = 0` solution in an even mass well over ALL scaled rational polarizations `s = s_num / D in Q ∩ [-1, 1]` (Section 4, Eq. (4.1)), exact 1+1D chiral matrix anti-Hermiticity `(gamma^0 gamma^5)^T = -gamma^0 gamma^5` (Section 5), homogeneous chiral-circle bulk mass-gap positivity `E^2 = p^2 + sigma^2 + pi^2 >= D_0^2 > 0` (with inhomogeneous domain-wall zero-mode exclusion proved analytically via the Prufer phase-angle bound in Section 6), exact cancellation of tree-level angular bias at the large-N chiral-symmetric NJL_2 point `G_s = G_p`, and `Z_2` anomaly potential minima & barrier `Delta V = 2 c_eff D_0^2 > 0` over all scaled rationals `cos(2*theta) in Q ∩ [-1, 1]` (Section 6, Eq. (6.1)).
- `CheckNegative.lean`: Sharpness witnesses (`N1..N3`).
- `CheckAxioms.lean`: `#print axioms` audit across every public theorem.

## Verification

```bash
lake build E2_II_EmergentChirality E2_II_EmergentChirality.CheckAxioms
```
