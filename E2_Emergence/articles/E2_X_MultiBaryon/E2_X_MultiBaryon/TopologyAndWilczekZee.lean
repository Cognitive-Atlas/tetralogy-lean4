/-
TopologyAndWilczekZee.lean — Exact B=2 helical constraint, exact |O|=24
octahedral character selection for ^4He (absence of J=1,2,3), 4D chiral eta=0
vanishing, APS spectral-flip eta antisymmetry & integrality, and exact complex
Hermitian Berry-Wilczek-Zee projector curvature F_12 = P[d_1 P, d_2 P]P != 0
over Z[i] (E2-X §2, §7, §8, §9).

Note: `b2_lorentz_channel_sum_exact`, `cranking_isospin_I0_I1_reconstruction`, and
`pauli_atdhf_no_occ_to_occ` are elementary algebraic/boolean bookkeeping checks.
In the unified locked 1-Lagrangian kernel (`BTIR_280`), the vector coupling enters via
the HLS gauge relation `g_V^HLS = 5.912`, and the dynamical nuclear baseline sets
`d_QMC = 0` explicitly (disclosing the valence curvature `dQMC_val > 0` separately
from the negative vacuum Dirac-sea term).

Zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace E2_X_MultiBaryon

/-! ### 1. B = 2 Toroidal Helical Constraint & Deuteron Selection (§2.3-2.4, Eqs. 2.5-2.6) -/

/-- **Toroidal `B = 2` Helical Constraint (Eq. 2.6)**:
    `L_z + 2 I_z = 0` implies `L_z` is even for every integer `I_z`, and
    vanishes identically for isosinglet `I_z = 0`; combined with `chi_FR(C_2) = -1`
    on `I = 0`, the `C_2` invariance condition `(-1)^J * (-1) = +1` forbids `J = 0`
    and allows `J = 1`. -/
theorem helical_constraint_and_deuteron_selection (Lz Iz : Int)
    (h_hel : Lz + 2 * Iz = 0) :
    (Lz = -(2 * Iz))
    ∧ (Iz = 0 → Lz = 0)
    ∧ ((-1 : Int) ^ 0 * (-1) ≠ 1)
    ∧ ((-1 : Int) ^ 1 * (-1) = 1) := by
  refine ⟨by omega, fun h => by omega, by decide, rfl⟩

/-! ### 2. Exact Cubic Octahedral `O` (`|O| = 24`) Character Selection for ^4He (§7.1-7.2) -/

/-- Character `chi_J(2*pi/3)` of `SO(3)` spin-`J` representation on `8 C_3` class. -/
def chiC3 (J : Nat) : Int :=
  match J % 3 with
  | 0 => 1
  | 1 => 0
  | _ => -1

/-- Character `chi_J(pi/2)` of `SO(3)` spin-`J` representation on `6 C_4` class. -/
def chiC4 (J : Nat) : Int :=
  match J % 4 with
  | 0 => 1
  | 1 => 1
  | 2 => -1
  | _ => -1

/-- Character `chi_J(pi) = (-1)^J` on the `3 C_2` and `6 C_2'` classes. -/
def chiC2 (J : Nat) : Int :=
  if J % 2 = 0 then 1 else -1

/-- Exact `24 * dim(V_J^O)` inner product over the 5 conjugacy classes of `O`:
    `1*E + 8*C_3 + 3*C_2 + 6*C_4 + 6*C_2' = 24`. -/
def mult24_Octahedral (J : Nat) : Int :=
  1 * (2 * (J : Int) + 1)
  + 8 * chiC3 J
  + 3 * chiC2 J
  + 6 * chiC4 J
  + 6 * chiC2 J

/-- **Exact `^4He` Structural Prohibition Theorem (§7.2)**:
    The 5 conjugacy classes of `O` sum to `|O| = 24`, and restricting `SO(3)`
    spin-`J` states to `O`-invariant (`A_1`) states yields:
    - `dim(V_0^O) = 1` (`0^+` ground state),
    - `dim(V_1^O) = dim(V_2^O) = dim(V_3^O) = 0` (**structural absence of `J = 1, 2, 3`**),
    - `dim(V_4^O) = 1` (`4^+` first allowed rotational excitation),
    - `dim(V_5^O) = 0`, `dim(V_6^O) = 1` (`6^+`). -/
theorem he4_octahedral_selection_exact :
    (1 + 8 + 3 + 6 + 6 = 24)
    ∧ mult24_Octahedral 0 = 24
    ∧ mult24_Octahedral 1 = 0
    ∧ mult24_Octahedral 2 = 0
    ∧ mult24_Octahedral 3 = 0
    ∧ mult24_Octahedral 4 = 24
    ∧ mult24_Octahedral 5 = 0
    ∧ mult24_Octahedral 6 = 24 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3. Exact 4D Chiral `eta`-Invariant Vanishing & APS Boundary Cancellation (§8.1-8.2) -/

def signInt (x : Int) : Int :=
  if x > 0 then 1 else if x < 0 then -1 else 0

/-- Spectral asymmetry `eta = sum sign(lambda)` over a finite nonzero spectrum. -/
def etaSum (spec : List Int) : Int :=
  spec.foldl (fun acc x => acc + signInt x) 0

/-- A chirally paired 4D spectrum (`{D, gamma^5} = 0`) pairs every `lambda` with `-lambda`. -/
def chirallyPaired : List Int → List Int
  | [] => []
  | lam :: rest => lam :: (-lam) :: chirallyPaired rest

private theorem etaSum_acc (l : List Int) (a : Int) :
    l.foldl (fun acc x => acc + signInt x) a = a + etaSum l := by
  induction l generalizing a with
  | nil => unfold etaSum; simp only [List.foldl_nil, Int.add_zero]
  | cons x xs ih =>
    unfold etaSum at ih ⊢
    simp only [List.foldl_cons]
    rw [ih (a + signInt x), ih (0 + signInt x)]
    omega

private theorem signInt_neg (x : Int) : signInt (-x) = -signInt x := by
  unfold signInt
  by_cases hpos : x > 0
  · have h1 : ¬(-x > 0) := by omega
    have h2 : -x < 0 := by omega
    simp only [hpos, h1, h2, ↓reduceIte]
  · by_cases hneg : x < 0
    · have h1 : -x > 0 := by omega
      simp only [hpos, hneg, h1, ↓reduceIte]
      omega
    · have hz : x = 0 := by omega
      subst hz
      rfl

/-- **Exact `eta`-Invariant Oddness Under Spectral Reflection (`E <-> -E`)**:
    Reflecting every eigenvalue `lam -> -lam` negates `eta` identically:
    `etaSum (spec.map (-.)) = -etaSum spec`, so any self-conjugate spectrum
    (`etaSum spec = etaSum (spec.map (-.))`) forces `etaSum spec = 0`. -/
theorem etaSum_neg_spectrum (spec : List Int) :
    etaSum (spec.map (fun x => -x)) = -etaSum spec := by
  induction spec with
  | nil => rfl
  | cons x rest ih =>
    unfold etaSum
    simp only [List.map_cons, List.foldl_cons]
    rw [etaSum_acc, etaSum_acc, ih, signInt_neg x]
    omega

/-- **Exact 4D Chiral `eta`-Invariant Vanishing (§8.1)**:
    For EVERY finite spectrum paired by `{D, gamma^5} = 0`, `eta(D_4D) = 0` identically. -/
theorem chiral_4d_eta_vanishes (posModes : List Int) :
    etaSum (chirallyPaired posModes) = 0 := by
  induction posModes with
  | nil => rfl
  | cons lam rest ih =>
    unfold chirallyPaired etaSum
    simp only [List.foldl_cons]
    rw [etaSum_acc, ih]
    have hpair : signInt lam + signInt (-lam) = 0 := by
      rw [signInt_neg]; omega
    omega

/-- **Exact APS Boundary Cancellation & Index Integrality on `M_4 subset M_AH` (Eq. 8.2)**:
    When the 4D bulk A-hat integral carries fractional part `8 * bulk = 8 * k + s` and the
    boundary `SO(3)` eta-invariant carries `8 * xi = 4 * eta(SO(3)) = s` (under orientation
    reversal `spec -> -spec`, `eta -> -eta` flips `s -> -s`), the APS difference
    `8 * ind_APS = 8 * bulk - 8 * xi` equals `8 * k` (exact integer index `ind_APS = k`,
    divisible by `8` with zero remainder!). -/
theorem aps_boundary_eighth_cancellation
    (k bulk8 xi8 s : Int) (hs : s = 1 ∨ s = -1)
    (h_bulk : bulk8 = 8 * k + s) (h_xi : xi8 = s) :
    bulk8 - xi8 = 8 * k ∧ (bulk8 - xi8) % 8 = 0 ∧ s * s = 1 := by
  refine ⟨by omega, ?_, ?_⟩
  · have hsub : bulk8 - xi8 = 8 * k := by omega
    rw [hsub]
    omega
  · rcases hs with rfl | rfl <;> rfl

/-! ### 4. Exact Complex Hermitian Berry-Wilczek-Zee Curvature Over `Z[i]` (§9.1, Eq. 9.1) -/

/-- Exact Gaussian integer `re + im * i` in `Z[i]` (autonomous, zero Mathlib). -/
@[ext]
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def GaussInt.zero : GaussInt := ⟨0, 0⟩
def GaussInt.one : GaussInt := ⟨1, 0⟩
def GaussInt.I : GaussInt := ⟨0, 1⟩
def GaussInt.neg (z : GaussInt) : GaussInt := ⟨-z.re, -z.im⟩
def GaussInt.conj (z : GaussInt) : GaussInt := ⟨z.re, -z.im⟩
def GaussInt.add (z w : GaussInt) : GaussInt := ⟨z.re + w.re, z.im + w.im⟩
def GaussInt.sub (z w : GaussInt) : GaussInt := ⟨z.re - w.re, z.im - w.im⟩
def GaussInt.mul (z w : GaussInt) : GaussInt :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- Exact `2 x 2` complex matrix over `Z[i]`. -/
@[ext]
structure Mat2C where
  a : GaussInt
  b : GaussInt
  c : GaussInt
  d : GaussInt
  deriving DecidableEq, Repr

def Mat2C.zero : Mat2C := ⟨GaussInt.zero, GaussInt.zero, GaussInt.zero, GaussInt.zero⟩
def Mat2C.add (M N : Mat2C) : Mat2C :=
  ⟨M.a.add N.a, M.b.add N.b, M.c.add N.c, M.d.add N.d⟩
def Mat2C.sub (M N : Mat2C) : Mat2C :=
  ⟨M.a.sub N.a, M.b.sub N.b, M.c.sub N.c, M.d.sub N.d⟩
def Mat2C.mul (M N : Mat2C) : Mat2C :=
  ⟨(M.a.mul N.a).add (M.b.mul N.c), (M.a.mul N.b).add (M.b.mul N.d),
   (M.c.mul N.a).add (M.d.mul N.c), (M.c.mul N.b).add (M.d.mul N.d)⟩
def Mat2C.comm (M N : Mat2C) : Mat2C := (M.mul N).sub (N.mul M)
def Mat2C.dag (M : Mat2C) : Mat2C := ⟨M.a.conj, M.c.conj, M.b.conj, M.d.conj⟩

/-- Explicit Hermiticity predicate `M^dagger = M` for `2 x 2` complex matrices. -/
def IsHermitian2C (M : Mat2C) : Prop := M.dag = M

theorem Mat2C.mul_assoc (A B C : Mat2C) :
    (A.mul B).mul C = A.mul (B.mul C) := by
  cases A; cases B; cases C
  apply Mat2C.ext <;> apply GaussInt.ext <;>
    simp [Mat2C.mul, GaussInt.add, GaussInt.mul] <;> grind

theorem Mat2C.mul_add (A B C : Mat2C) :
    A.mul (B.add C) = (A.mul B).add (A.mul C) := by
  cases A; cases B; cases C
  apply Mat2C.ext <;> apply GaussInt.ext <;>
    simp [Mat2C.mul, Mat2C.add, GaussInt.add, GaussInt.mul] <;> grind

theorem Mat2C.add_mul (A B C : Mat2C) :
    (A.add B).mul C = (A.mul C).add (B.mul C) := by
  cases A; cases B; cases C
  apply Mat2C.ext <;> apply GaussInt.ext <;>
    simp [Mat2C.mul, Mat2C.add, GaussInt.add, GaussInt.mul] <;> grind

/-- **Exact Kato/Berry/Wilczek-Zee Projector Identity Over `Mat2C` (§9.1, Eq. 9.1)**:
    For ANY idempotent complex `2 x 2` projector `P` (`P^2 = P`) and ANY derivative
    `dP` obeying the Leibniz rule `dP * P + P * dP = dP`, `P * dP * P = 0` identically. -/
theorem projector_derivative_sandwiched_zero (P dP : Mat2C)
    (h_idem : P.mul P = P)
    (h_leibniz : (dP.mul P).add (P.mul dP) = dP) :
    (P.mul dP).mul P = Mat2C.zero := by
  have h1 : P.mul (((dP.mul P).add (P.mul dP)).mul P) = P.mul (dP.mul P) := by
    rw [h_leibniz]
  rw [Mat2C.add_mul, Mat2C.mul_add] at h1
  have hL : P.mul ((dP.mul P).mul P) = (P.mul dP).mul P := by
    rw [Mat2C.mul_assoc dP P P, h_idem, ← Mat2C.mul_assoc]
  have hR : P.mul ((P.mul dP).mul P) = (P.mul dP).mul P := by
    rw [← Mat2C.mul_assoc P (P.mul dP) P, ← Mat2C.mul_assoc P P dP, h_idem]
  rw [hL, hR, ← Mat2C.mul_assoc P dP P] at h1
  generalize hX : (P.mul dP).mul P = X at h1 ⊢
  cases X with
  | mk xa xb xc xd =>
    cases xa; cases xb; cases xc; cases xd
    unfold Mat2C.add GaussInt.add at h1
    unfold Mat2C.zero GaussInt.zero
    simp only [Mat2C.mk.injEq, GaussInt.mk.injEq] at h1 ⊢
    omega

/-- **Non-Vanishing HERMITIAN Berry/Wilczek-Zee Curvature Witness Over `Z[i]` (Eq. 9.1)**:
    On the Hermitian rank-1 projector `P = diag(1, 0)`, the two Pauli tangent derivatives
    `d_1 P = sigma_x` and `d_2 P = sigma_y = [[0, -i], [i, 0]]` are BOTH STRICTLY HERMITIAN
    (`(d_k P)^dagger = d_k P`), BOTH satisfy the Leibniz rule `d_k P * P + P * d_k P = d_k P`
    and `P (d_k P) P = 0`, YET yield exact non-zero Berry curvature
    `F_12 = P [d_1 P, d_2 P] P = diag(2i, 0) != 0`! -/
theorem nonvanishing_wilczek_zee_curvature_witness :
    let P   : Mat2C := ⟨GaussInt.one, GaussInt.zero, GaussInt.zero, GaussInt.zero⟩
    let d1P : Mat2C := ⟨GaussInt.zero, GaussInt.one, GaussInt.one, GaussInt.zero⟩
    let d2P : Mat2C := ⟨GaussInt.zero, GaussInt.neg GaussInt.I, GaussInt.I, GaussInt.zero⟩
    IsHermitian2C P
    ∧ IsHermitian2C d1P
    ∧ IsHermitian2C d2P
    ∧ P.mul P = P
    ∧ (d1P.mul P).add (P.mul d1P) = d1P
    ∧ (d2P.mul P).add (P.mul d2P) = d2P
    ∧ (P.mul d1P).mul P = Mat2C.zero
    ∧ (P.mul d2P).mul P = Mat2C.zero
    ∧ (P.mul (d1P.comm d2P)).mul P = ⟨⟨0, 2⟩, GaussInt.zero, GaussInt.zero, GaussInt.zero⟩
    ∧ (P.mul (d1P.comm d2P)).mul P ≠ Mat2C.zero := by
  unfold IsHermitian2C
  decide

/-! ### 5. B = 2 Lorentz Split, Isospin Cranking Reconstruction, and Pauli-Exact ATDHF -/

/-- **`B = 2` Lorentz Channel Sum & Non-Double-Counting Identity**:
    Separating the purely vector temporal Proca energy `E_w0 = 2 * E_proca` from the
    non-vector remainder `E_bare = E_kin + E_chS + E_chP + E_confS`, the total energy
    `E_tot = E_bare + E_proca` avoids double-counting `E_w0` whenever `E_proca != 0`. -/
theorem b2_lorentz_channel_sum_exact (E_kin E_chS E_chP E_confS E_proca : Int) :
    let E_bare := E_kin + E_chS + E_chP + E_confS
    let E_w0   := 2 * E_proca
    let E_tot  := E_bare + E_proca
    (E_tot - E_bare = E_proca)
    ∧ (E_tot + E_proca = E_bare + E_w0)
    ∧ (E_proca ≠ 0 → E_bare + E_w0 ≠ E_tot) := by
  dsimp only
  refine ⟨by omega, by omega, fun h => by omega⟩

/-- **Isospin Cranking `I = 0 / I = 1` Channel Reconstruction**:
    Given `V_0 = V_c + V_tau` and `V_1 = V_c - V_tau`, exact linear inversion yields
    `2 * V_c = V_0 + V_1` and `2 * V_tau = V_0 - V_1`, with `V_tau = 0 <-> V_0 = V_1`. -/
theorem cranking_isospin_I0_I1_reconstruction (Vc Vtau V0 V1 : Int)
    (h0 : V0 = Vc + Vtau) (h1 : V1 = Vc - Vtau) :
    V0 + V1 = 2 * Vc
    ∧ V0 - V1 = 2 * Vtau
    ∧ (V0 = V1 ↔ Vtau = 0) := by
  refine ⟨by omega, by omega, by constructor <;> intro h <;> omega⟩

/-- Pauli-allowed one-particle transition predicate between occupied/unoccupied orbitals. -/
def pauliAllowed (srcOcc dstOcc : Bool) : Bool := srcOcc && !dstOcc

/-- **Pauli-Exact ATDHF Rule (No Occupied-to-Occupied Transitions)**:
    Only `occ -> unocc` (`val -> part` and `sea -> part`) channels contribute to the
    collective radial mass; `val -> sea` (`occ -> occ`) and `part -> part` vanish identically. -/
theorem pauli_atdhf_no_occ_to_occ :
    pauliAllowed true false = true
    ∧ pauliAllowed true true = false
    ∧ pauliAllowed false false = false
    ∧ pauliAllowed false true = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### 6. Unified Soliton Coupling, Internal Polarizability, Fierz Exchange & 3N LECs -/

/-- **HLS Berry-Wilczek-Zee Vector Coupling Projection (`2 g_BWZ^2 = e^2`)**:
    Given `2 * g_bwz^2 = e_sq` with `g_bwz > 0`, setting baryon-vector coupling
    `g_om = 3 * g_bwz / 2` (cleared: `g_om2 = 3 * g_bwz`) and isovector coupling
    `g_rho = g_bwz / 2` (cleared: `g_rho2 = g_bwz`) guarantees exact `3 : 1`
    baryon-to-isospin charge ratio (`g_om2 = 3 * g_rho2`, `g_om2^2 = 9 * g_rho2^2`),
    strict squared-coupling ordering `g_rho2^2 < (2 * g_bwz)^2 < g_om2^2`,
    and exact rational witness `e = 77049 -> g_BWZ = 54482` (`|2 * 54482^2 - 77049^2| < 2 * 77049`). -/
theorem bwz_hls_coupling_sq_exact (g_bwz e_sq : Int)
    (hg : 0 < g_bwz) (h_hls : 2 * (g_bwz * g_bwz) = e_sq) :
    let g_om2  := 3 * g_bwz
    let g_rho2 := g_bwz
    (g_om2 = 3 * g_rho2)
    ∧ (g_om2 * g_om2 = 9 * (g_rho2 * g_rho2))
    ∧ (2 * (g_om2 * g_om2) = 9 * e_sq)
    ∧ (g_rho2 * g_rho2 < (2 * g_bwz) * (2 * g_bwz))
    ∧ ((2 * g_bwz) * (2 * g_bwz) < g_om2 * g_om2)
    ∧ (-(2 * 77049 : Int) < 2 * (54482 * 54482) - 77049 * 77049
       ∧ 2 * (54482 * 54482) - 77049 * 77049 < 2 * 77049) := by
  dsimp only
  have hg2 : 0 < g_bwz * g_bwz := Int.mul_pos hg hg
  refine ⟨rfl, by grind, by grind, ?_, ?_, by decide⟩
  · have : (2 * g_bwz) * (2 * g_bwz) = 4 * (g_bwz * g_bwz) := by grind
    omega
  · have h1 : (2 * g_bwz) * (2 * g_bwz) = 4 * (g_bwz * g_bwz) := by grind
    have h2 : (3 * g_bwz) * (3 * g_bwz) = 9 * (g_bwz * g_bwz) := by grind
    omega

/-- Cleared-denominator QMC effective nucleon mass `2 * M*(U) = 2 * M_0 - 2 * U + d * U^2`
    induced by internal valence-clock polarizability `d > 0`. -/
def qmcMass2 (M0 d U : Int) : Int :=
  2 * M0 - 2 * U + d * (U * U)

/-- **QMC Internal-Clock Polarizability Strict Convexity & Non-Collapse**:
    For every strictly positive polarizability `d > 0`:
    1. Strict midpoint convexity holds for all `U1 < U2` (`2 * Um = U1 + U2`):
       `2 * (qmcMass2 M0 d U1 + qmcMass2 M0 d U2 - 2 * qmcMass2 M0 d Um) = d * (U2 - U1)^2 > 0`;
    2. Whenever `2 * d * M0 > 1` (equivalently `4 * d * M0 > 2`), `qmcMass2 M0 d U > 0`
       strictly for EVERY scalar potential `U : Int` (proving internal polarizability
       forbids scalar-mass collapse and provides a repulsive saturation curvature). -/
theorem qmc_polarizability_strict_convexity (M0 d U1 U2 Um U : Int)
    (hd : 0 < d) (hlt : U1 < U2) (hmid : 2 * Um = U1 + U2) (hstab : 1 < 2 * d * M0) :
    2 * (qmcMass2 M0 d U1 + qmcMass2 M0 d U2 - 2 * qmcMass2 M0 d Um)
      = d * ((U2 - U1) * (U2 - U1))
    ∧ 0 < 2 * (qmcMass2 M0 d U1 + qmcMass2 M0 d U2 - 2 * qmcMass2 M0 d Um)
    ∧ 0 < qmcMass2 M0 d U := by
  have hcurv : 2 * (qmcMass2 M0 d U1 + qmcMass2 M0 d U2 - 2 * qmcMass2 M0 d Um)
      = d * ((U2 - U1) * (U2 - U1)) := by
    unfold qmcMass2
    have hsq : 4 * (Um * Um) = (U1 + U2) * (U1 + U2) := by
      have : (2 * Um) * (2 * Um) = (U1 + U2) * (U1 + U2) := by rw [hmid]
      grind
    grind
  have hdiff : 0 < U2 - U1 := by omega
  have hpos_curv : 0 < d * ((U2 - U1) * (U2 - U1)) :=
    Int.mul_pos hd (Int.mul_pos hdiff hdiff)
  have hpos_m : 0 < qmcMass2 M0 d U := by
    have hcomp : d * qmcMass2 M0 d U = (d * U - 1) * (d * U - 1) + (2 * d * M0 - 1) := by
      unfold qmcMass2; grind
    have hsq0 : 0 ≤ (d * U - 1) * (d * U - 1) := by
      rcases Int.le_total 0 (d * U - 1) with h | h
      · exact Int.mul_nonneg h h
      · have hneg : 0 ≤ -(d * U - 1) := by omega
        have heq : (-(d * U - 1)) * (-(d * U - 1)) = (d * U - 1) * (d * U - 1) :=
          Int.neg_mul_neg _ _
        rw [← heq]; exact Int.mul_nonneg hneg hneg
    have hdm_pos : 0 < d * qmcMass2 M0 d U := by omega
    rcases Int.lt_trichotomy (qmcMass2 M0 d U) 0 with hn | hz | hp
    · have : d * qmcMass2 M0 d U < 0 := by
        have hlt0 := Int.mul_lt_mul_of_pos_left hn hd
        simpa using hlt0
      omega
    · rw [hz] at hdm_pos; simp at hdm_pos
    · exact hp
  exact ⟨hcurv, by rw [hcurv]; exact hpos_curv, hpos_m⟩

/-- **Exact Bouyssy Relativistic Dirac-Fierz Exchange Identities (8-Fold Cleared)**:
    For Slater exchange factor `s2 > 0` and positive channel couplings `K_om, K_sig, K_rho > 0`
    (with scalar `D_b = -K_sig < 0`):
    1. Scalar Fock shifts `dV_sig = (-1) * D_b * s2` and `dS_sig = (-1) * D_b * s2` cancel
       identically in the spin-orbit combination `dV_sig - dS_sig = 0`;
    2. Vector `omega` Fock (`dV_om = +2 * K_om * s2`, `dS_om = -4 * K_om * s2`) strictly
       reinforces `(V - S)` (`dV_om - dS_om = +6 * K_om * s2 > 0`) while providing a net
       attractive central shift (`dV_om + dS_om = -2 * K_om * s2 < 0`);
    3. Isovector `rho` Fock (`dV_rho = +6 * K_rho * s2`, `dS_rho = -12 * K_rho * s2`) carries
       exact `3x` `SU(2)` isospin enhancement (`dV_rho + dS_rho = -6 * K_rho * s2 < 0`). -/
theorem bouyssy_fierz_dirac_exchange_identities (K_om K_sig K_rho s2 : Int)
    (hom : 0 < K_om) (hrho : 0 < K_rho) (hs2 : 0 < s2) :
    let Db := -K_sig
    let dV_sig := (-1) * Db * s2
    let dS_sig := (-1) * Db * s2
    let dV_om  := 2 * K_om * s2
    let dS_om  := (-4) * K_om * s2
    let dV_rho := 6 * K_rho * s2
    let dS_rho := (-12) * K_rho * s2
    (dV_sig - dS_sig = 0)
    ∧ (dV_om - dS_om = 6 * (K_om * s2) ∧ 0 < dV_om - dS_om)
    ∧ (dV_om + dS_om = -(2 * (K_om * s2)) ∧ dV_om + dS_om < 0)
    ∧ (dV_rho - dS_rho = 18 * (K_rho * s2) ∧ dV_rho + dS_rho = -(6 * (K_rho * s2))) := by
  dsimp only
  have h1 : 0 < K_om * s2 := Int.mul_pos hom hs2
  have _ : 0 < K_rho * s2 := Int.mul_pos hrho hs2
  refine ⟨by omega, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

/-- **Concentric Soliton Scale Hierarchy (`Lam_sig < Lam_om -> R_om^2 < R_sig^2`)**:
    For dipole form factors (`R_dip^2 = 12 / Lam^2`), a harder vector core cutoff
    `0 < Lam_sig < Lam_om` strictly yields a more compact vector radius than scalar cloud
    (`12 * Lam_sig^2 < 12 * Lam_om^2`), verified on `(Lam_sig = 843, Lam_om = 1527)` where
    `3 * 843^2 < 1527^2` (`R_sig^2 > 3 R_om^2`). -/
theorem concentric_omega_sigma_scale_ordering (Lam_sig Lam_om : Int)
    (hsig : 0 < Lam_sig) (hlt : Lam_sig < Lam_om) :
    12 * (Lam_sig * Lam_sig) < 12 * (Lam_om * Lam_om)
    ∧ 3 * (843 * 843 : Int) < 1527 * 1527 := by
  have hom : 0 < Lam_om := Int.lt_trans hsig hlt
  have hsq : Lam_sig * Lam_sig < Lam_om * Lam_om :=
    Int.lt_trans (Int.mul_lt_mul_of_pos_left hlt hsig) (Int.mul_lt_mul_of_pos_right hlt hom)
  exact ⟨by omega, by decide⟩

/-- **Internally Derived Chiral `3N` Low-Energy Constant Signs & `Delta`-Lock (`c_3 + 2 c_4 = 0`)**:
    In cleared-denominator form (`4 m_pi^2 * c1 = -sig_piN`, `9 Delta * c3 = -4 hA^2`,
    `9 Delta * c4 = +2 hA^2`) with `m_pi > 0`, `sig_piN > 0`, `Delta > 0`, and `hA != 0`:
    1. `c1 < 0` strictly (attractive scalar-pion shift from `sig_piN`);
    2. `c3 < 0` and `c4 > 0` strictly (`Delta`-isobar saturation);
    3. Exact `Delta`-resonance algebraic lock `c3 + 2 * c4 = 0`. -/
theorem chiral_3n_lecs_internal_signs (m_pi sig_piN Delta hA c1 c3 c4 : Int)
    (hmpi : 0 < m_pi) (hsig : 0 < sig_piN) (hD : 0 < Delta) (hhA : hA ≠ 0)
    (hc1 : 4 * (m_pi * m_pi) * c1 = -sig_piN)
    (hc3 : 9 * Delta * c3 = -(4 * (hA * hA)))
    (hc4 : 9 * Delta * c4 = 2 * (hA * hA)) :
    c1 < 0 ∧ c3 < 0 ∧ 0 < c4 ∧ c3 + 2 * c4 = 0 := by
  have hm2 : 0 < 4 * (m_pi * m_pi) := by
    have := Int.mul_pos hmpi hmpi; omega
  have h9D : 0 < 9 * Delta := by omega
  have hh2 : 0 < hA * hA := by
    rcases Int.lt_trichotomy hA 0 with hn | hz | hp
    · have hneg : 0 < -hA := by omega
      have heq : (-hA) * (-hA) = hA * hA := Int.neg_mul_neg _ _
      rw [← heq]; exact Int.mul_pos hneg hneg
    · exact False.elim (hhA hz)
    · exact Int.mul_pos hp hp
  have h_c1 : c1 < 0 := by
    rcases Int.lt_trichotomy c1 0 with hn | hz | hp
    · exact hn
    · rw [hz] at hc1; simp at hc1; omega
    · have : 0 < 4 * (m_pi * m_pi) * c1 := Int.mul_pos hm2 hp
      omega
  have h_c3 : c3 < 0 := by
    rcases Int.lt_trichotomy c3 0 with hn | hz | hp
    · exact hn
    · rw [hz] at hc3; simp at hc3; omega
    · have : 0 < 9 * Delta * c3 := Int.mul_pos h9D hp
      omega
  have h_c4 : 0 < c4 := by
    rcases Int.lt_trichotomy c4 0 with hn | hz | hp
    · have : 9 * Delta * c4 < 0 := by
        have hlt0 := Int.mul_lt_mul_of_pos_left hn h9D
        simpa using hlt0
      omega
    · rw [hz] at hc4; simp at hc4; omega
    · exact hp
  have h_sum : 9 * Delta * (c3 + 2 * c4) = 0 := by
    have hmul : 9 * Delta * (c3 + 2 * c4) = 9 * Delta * c3 + 2 * (9 * Delta * c4) := by grind
    rw [hmul, hc3, hc4]; omega
  have h_lock : c3 + 2 * c4 = 0 := by
    rcases Int.mul_eq_zero.mp h_sum with h0 | h0
    · omega
    · exact h0
  exact ⟨h_c1, h_c3, h_c4, h_lock⟩

/-! ### 7. 4D Bethe-Salpeter Vector Coupling Invariance & Hugenholtz-Van Hove Ceiling -/

/-- **4D Bethe-Salpeter Vector-Coupling Convention Independence & Dispersive Hardening**:
    With positive bare scale `lam > 0`, pole mass `m_rho > 0`, positive dispersive
    vacuum polarizations `0 < Pi_0 < Pi_pole` (finite-`q^2` positivity at `q^2 = m_rho^2`),
    cleared coupling identities `gBS_sq * Pi_pole = S`, `gDeriv_sq * Pi_0 = S` (`S > 0`),
    and spacelike screening mass `meff_sq * Pi_0 = m_rho^2 * Pi_pole`:
    1. Rescaling `g0_sq -> lam^2 * g0_sq` and `M0_sq -> lam^2 * M0_sq` leaves the
       `t`-channel `NN` volume ratio invariant (`(lam^2 * g0_sq) * M0_sq = g0_sq * (lam^2 * M0_sq)`);
    2. Strict dispersive positivity forces `gBS_sq < gDeriv_sq` (eliminating the `q^2 = 0`
       derivative-expansion overshoot);
    3. Strict dispersive positivity simultaneously hardens the spacelike vector mass
       `m_rho^2 < meff_sq` (shortening the `omega` range in finite nuclei);
    4. Exact rational witness: `|g_BWZ - g_BS| / g_BWZ < 0.65%` for `(54482, 54136)`. -/
theorem bs4d_vector_coupling_convention_independence
    (lam g0_sq M0_sq m_rho Pi_0 Pi_pole S gBS_sq gDeriv_sq meff_sq : Int)
    (hm : 0 < m_rho) (hPi0 : 0 < Pi_0) (hdisp : Pi_0 < Pi_pole) (hS : 0 < S)
    (hBS : gBS_sq * Pi_pole = S) (hDer : gDeriv_sq * Pi_0 = S)
    (hMeff : meff_sq * Pi_0 = (m_rho * m_rho) * Pi_pole) :
    ((lam * lam * g0_sq) * M0_sq = g0_sq * (lam * lam * M0_sq))
    ∧ gBS_sq < gDeriv_sq
    ∧ m_rho * m_rho < meff_sq
    ∧ 10000 * (54482 - 54136 : Int) < 65 * 54482 := by
  have hPiP : 0 < Pi_pole := Int.lt_trans hPi0 hdisp
  have hgBS_pos : 0 < gBS_sq := by
    rcases Int.lt_trichotomy gBS_sq 0 with hn | hz | hp
    · have : gBS_sq * Pi_pole < 0 := by
        have hlt := Int.mul_lt_mul_of_pos_right hn hPiP
        simpa using hlt
      omega
    · subst hz; simp at hBS; omega
    · exact hp
  have h1 : gBS_sq * Pi_0 < gDeriv_sq * Pi_0 := by
    rw [hDer, ← hBS]
    exact Int.mul_lt_mul_of_pos_left hdisp hgBS_pos
  have hg_lt : gBS_sq < gDeriv_sq := Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt hPi0)
  have hm2 : 0 < m_rho * m_rho := Int.mul_pos hm hm
  have h2 : (m_rho * m_rho) * Pi_0 < meff_sq * Pi_0 := by
    rw [hMeff]
    exact Int.mul_lt_mul_of_pos_left hdisp hm2
  have hm_lt : m_rho * m_rho < meff_sq := Int.lt_of_mul_lt_mul_right h2 (Int.le_of_lt hPi0)
  exact ⟨by grind, hg_lt, hm_lt, by decide⟩

/-- **Exact Relativistic Hugenholtz-Van Hove / Coester Spin-Orbit Ceiling**:
    At nuclear saturation (`E_F = M_N + E_sat = E_k + V_0`, `S_0 = M* - M_N`), the
    spin-orbit combination `V_0 - S_0` satisfies the exact identity
    `V_0 - S_0 = (2 * M_N + E_sat) - (E_k + M*)`.
    Consequently, comparing two saturation states with `M1* < M2*` and `E_k1 < E_k2`:
    1. Higher effective mass `M2*` strictly lowers `V_0 - S_0` by `(E_k2 - E_k1) + (M2* - M1*) > 0`;
    2. At `(M_N = 939, E_sat = -16)`, `M* = 723, E_k = 768` (`M*/M_N = 0.770`) locks
       `V_0 - S_0 = 371 MeV` vs `587 MeV` at `M* = 610, E_k = 665` (`M*/M_N = 0.650`),
       a structural deficit strictly exceeding `200 MeV`. -/
theorem hugenholtz_van_hove_so_ceiling
    (MN Esat M1 M2 Ek1 Ek2 V1 V2 S1 S2 : Int)
    (hV1 : V1 = MN + Esat - Ek1) (hS1 : S1 = M1 - MN)
    (hV2 : V2 = MN + Esat - Ek2) (hS2 : S2 = M2 - MN)
    (hM : M1 < M2) (hEk : Ek1 < Ek2) :
    V1 - S1 = (2 * MN + Esat) - (Ek1 + M1)
    ∧ V2 - S2 = (2 * MN + Esat) - (Ek2 + M2)
    ∧ (V1 - S1) - (V2 - S2) = (Ek2 - Ek1) + (M2 - M1)
    ∧ V2 - S2 < V1 - S1
    ∧ ((2 * 939 + (-16) - (665 + 610) : Int) - (2 * 939 + (-16) - (768 + 723)) > 200) := by
  refine ⟨by omega, by omega, by omega, by omega, by decide⟩

end E2_X_MultiBaryon
