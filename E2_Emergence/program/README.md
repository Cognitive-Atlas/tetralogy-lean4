# E2 Emergence Programme — GitHub-Only Assembly & Inter-Programme Bridge (`E1 -> E2`)

**Toolchain**: `leanprover/lean4:v4.36.0-rc2` (pure Lean 4 core — **ZERO Mathlib**, **ZERO `sorry`**, **ZERO custom axioms**, **ZERO `native_decide`**).

This directory is the GitHub-only programme assembly layer importing all **13 standalone zero-Mathlib `E2` article packages** (`E2-0..V, VII..XIII`) under `../articles/` PLUS **3 standalone `E1` packages** (`E1-II, E1-III, E1-IV`) under `../../E1_Foundations/articles/`.

## 8 Typed Bridges (`7` Intra-`E2` + `1` Inter-Programme `E1 -> E2`)

1. `Bridge_E20_to_E2I_E2II.lean`: Connects `E2-0` (dispersive no-go, Soler 1D core mass, one-body spectral truncation) to `E2-I` (`SU(2)/SU(3)/GMO/2T/O->D_3`) and `E2-II` (Well vs Kink Callias index `0` vs `-1`).
2. `Bridge_E2II_to_E2VII.lean`: Connects `E2-II` (chiral-circle mass gap) to `E2-VII` (unitary radial CPT mirror + All-Orders `F`-Parity Theorem incl. `F'', F'''` + WZW odd baryon density).
3. `Bridge_E2VII_to_E2VIII.lean`: Connects `E2-VII` (exact `4 x 4` Dirac C-conjugation: `g_V -> -g_V, g_A -> +g_A`, beta-width invariance) to `E2-VIII` (`E2_VIII_SpectralTruncation`: static `O(Omega^0)` Wigner–Eckart zero vs. non-vanishing cranked `O(Omega^1)` `mu_IS^(crank) != 0`).
4. `Bridge_E2V_to_E2XIII.lean`: Clean v2 ring-isomorphism adapter (`adaptContract_E2V_to_E2XIII` matching `E2_XIII_SMClosure.canonicalFiniteSMContract` identically) connecting standalone `E2-V` and standalone `E2-XIII` with ZERO shared `CoreInterfaces/`.
5. `Bridge_E2III_IV_to_E2IX.lean`: Connects `E2-III` (Faddeev–Bogomolny bound) and `E2-IV` (canonical Gasymov–Levitan `Q^2 = M_q^2 I_2`) to `E2-IX` (Lichnerowicz `b_1 = 0`, `a_4 = 11/12`, `R_ind(S^3) = 6`).
6. `Bridge_E2IX_to_E2X_E2XI.lean`: Connects `E2-IX` (`SU(3)` KvBLL) and `E2-X` (`^4He` octahedral selection & complex Hermitian Wilczek–Zee `P(dP)P = 0`) to `E2-XI` (all 8 nuclear magic numbers, Schmidt parities, and Dirac `(V - S)` spin-orbit amplification).
7. `Bridge_E2XII_to_E2XIII.lean`: Exact `16`-Weyl hypercharge (`9/10 + 1/10`, `Tr_16((6Y)^2) = 120`) agreement between `E2-XII` and `E2-XIII`.
8. `Bridge_E1_to_E2.lean`: First verified inter-programme Tetralogy Bridge connecting `E1_Foundations` (`E1-II`, `E1-III`, `E1-IV`) directly to `E2_Emergence` (`E2-0`, `E2-VII`, `E2-VIII`).

## Verification

```bash
lake build E2_Emergence E2_Emergence.CheckAxioms
```
