/-
  E2_XIV_FlavorHopfUnification.HopfBundleConjugation
  Exact algebraic formalization of Branch III (strictly 4D collective Hopf sphere S^2 = SU(2)/U(1)):
    - Theorem 2: Exact U(1)-fiber charge classification under H~ = i sigma_2 H* (s_{H~} = -s_H)
      with N_g = 2|s| + 1 = 3, uniquely selecting Class 1 (+-1, +-1, +-1, 0) and
      Class 2 (0, -+1, +-1, +-1) (plus trivial s = 0), and Majorana bundle charge s_S = 2 s_N.
    - Theorem 3: Exact determinant phase-exponent cancellation for M_H = 0 and LLL sum m = 0,
      versus post-crossing Fock-Darwin anomalous chiral-phase shift sum m_u = +3 (audit fix B7).
    - Exact integer Standard Model gauge-charge table (6Y, 4C_2(SU(2)_L), 2T_3R) for Eq. (6.8),
      verifying Tr_16(6Y) = 0 and Tr_16((6Y)^2) = 120 (bridging directly to E2-XIII).
    - Proposition 3.2: Exact CP-even invariance of all 6 pairwise dot products on (S^2)^3
      under improper reflection R_y(x, y, z) = (x, -y, z), while the chiral tetrahedron
      volume V_tet = det(v_d - v_Q, v_u - v_Q, v_H - v_Q) strictly flips sign (V_tet -> -V_tet).
  Zero Mathlib, zero sorry, zero custom axioms.
-/

namespace E2_XIV_FlavorHopfUnification

/-! ### Theorem 2: Exact U(1)-Fiber Conjugation Classification on S^2 = SU(2)/U(1) -/

/-- Exact U(1)-fiber gauge invariance of `L_bar H d_R`, `L_bar H~ u_R` (with `s_{H~} = -s_H`),
    and the Majorana term `N_R^T C N_R S*` (`2 s_N - s_S = 0`). -/
def ValidHopfCharges (sL sD sU sH sS : Int) : Prop :=
  (-sL + sH + sD = 0) ∧ (-sL - sH + sU = 0) ∧ (2 * sU - sS = 0)

/-- Generation multiplicity `N_g(s) = 2|s| + 1` of the lowest Landau level `j = |s|`
    (or `j = 1` triplet when `s = 0`). Requiring `N_g = 3` on right-handed sectors fixes
    `|sD| = 1` and `|sU| = 1` (i.e. `sD in {-1, 1}`, `sU in {-1, 1}`). -/
def HasThreeGenRight (sD sU : Int) : Prop :=
  (sD = 1 ∨ sD = -1) ∧ (sU = 1 ∨ sU = -1)

/-- **Theorem 2 (Exact U(1)-Fiber Conjugation Classification for Single-Higgs 4D Hopf Sphere)**:
    For ANY integer bundle charges `(sL, sD, sU, sH, sS)` satisfying exact `H~ = i sigma_2 H*`
    conjugation (`ValidHopfCharges`) and three-generation right-handed monopole bundles
    (`|sD| = |sU| = 1`), the solution set splits exhaustively into:
      - **Class 1 (`sH = 0`, `H in O(0)`)**: `(sL, sD, sU, sH, sS) = (+1, +1, +1, 0, +2)` or `(-1, -1, -1, 0, -2)`;
      - **Class 2 (`|sH| = 1`, `H in O(+-2)`)**: `(sL, sD, sU, sH, sS) = (0, -1, +1, +1, +2)` or `(0, +1, -1, -1, -2)`.
    In particular, NO solution with `|sL| = 1` and `sH != 0` exists! -/
theorem thm2_hopf_conjugation_classification (sL sD sU sH sS : Int)
    (hvalid : ValidHopfCharges sL sD sU sH sS)
    (h3g : HasThreeGenRight sD sU) :
    (sL = 1 ∧ sD = 1 ∧ sU = 1 ∧ sH = 0 ∧ sS = 2)
    ∨ (sL = -1 ∧ sD = -1 ∧ sU = -1 ∧ sH = 0 ∧ sS = -2)
    ∨ (sL = 0 ∧ sD = -1 ∧ sU = 1 ∧ sH = 1 ∧ sS = 2)
    ∨ (sL = 0 ∧ sD = 1 ∧ sU = -1 ∧ sH = -1 ∧ sS = -2) := by
  rcases hvalid with ⟨h1, h2, h3⟩
  rcases h3g with ⟨hd | hd, hu | hu⟩ <;> omega

/-- **Theorem 2 Corollary (Trivial Neutral Solution When `sD = sU = 0`)**:
    When all monopole charges vanish (`sD = sU = 0`), `ValidHopfCharges` forces the trivial
    unmagnetized solution `sL = sD = sU = sH = sS = 0` (audit fix M6). -/
theorem thm2_trivial_zero_flux_solution (sL sH sS : Int)
    (hvalid : ValidHopfCharges sL 0 0 sH sS) :
    sL = 0 ∧ sH = 0 ∧ sS = 0 := by
  rcases hvalid with ⟨h1, h2, h3⟩
  omega

/-- Exact Majorana bundle degree `c_1(S) = 2 s_S = 4 s_N`: for `s_N = +1`, `S in O(+4)`. -/
theorem thm2_majorana_bundle_O4 (sN sS : Int) (hM : 2 * sN - sS = 0) (hsN : sN = 1) :
    2 * sS = 4 := by
  omega

/-! ### Theorem 3: Exact Determinant Phase Exponent & Post-Crossing Fock-Darwin Anomaly -/

/-- Exact integer phase exponent of `det(Y_u Y_d)` in Theorem 3 Eq. (6.7):
    `Phi_det = 3 M_H (phi_d - phi_u) - (phi_d + phi_u) sum_Q - psi_d sum_d - psi_u sum_u`. -/
def detPhaseExponent (MH sumQ sumD sumU phiD phiU psiD psiU : Int) : Int :=
  3 * MH * (phiD - phiU) - (phiD + phiU) * sumQ - psiD * sumD - psiU * sumU

/-- Sum of magnetic quantum numbers of a 3-generation triplet `(m1, m2, m3)`. -/
def tripletSum (m1 m2 m3 : Int) : Int := m1 + m2 + m3

/-- **Theorem 3a (Exact Tree-Level Strong-CP Protection for Real Axisymmetric `M_H = 0` and LLL)**:
    For `M_H = 0` and the pre-crossing LLL triplet `m = (-1, 0, +1)` on `(Q_L, d_R, u_R)`,
    `detPhaseExponent = 0` identically for ALL Euler angles `(phi_d, phi_u, psi_d, psi_u)`,
    forcing `det(Y_u Y_d) in R` (`bar_theta_tree in {0, pi}`) even when `phi_u != phi_d`
    generates nonzero CKM CP violation `J_CP != 0`. -/
theorem thm3_lll_axisymmetric_strongCP_zero (phiD phiU psiD psiU : Int) :
    detPhaseExponent 0 (tripletSum (-1) 0 1) (tripletSum (-1) 0 1) (tripletSum (-1) 0 1)
      phiD phiU psiD psiU = 0 := by
  unfold detPhaseExponent tripletSum
  omega

/-- **Theorem 3b (Post-Crossing Fock-Darwin Chiral-Phase Shift, Audit Fix B7)**:
    When `u_R` crosses into the strong-dipole triplet `m_u = (+1, 0, +2)` while `Q_L, d_R`
    remain in `(-1, 0, +1)` and `M_H = 0`, `tripletSum 1 0 2 = +3`, so the determinant phase
    exponent reduces identically to `-3 * psi_u` (coupling `arg det(Y_u Y_d)` directly to
    the right-handed `U(1)_R` fiber phase `psi_u` and bare `theta_QCD` via the QCD anomaly). -/
theorem thm3_post_crossing_uR_chiral_shift (phiD phiU psiD psiU : Int) :
    tripletSum 1 0 2 = 3
    ∧ detPhaseExponent 0 (tripletSum (-1) 0 1) (tripletSum (-1) 0 1) (tripletSum 1 0 2)
        phiD phiU psiD psiU = -(3 * psiU) := by
  unfold detPhaseExponent tripletSum
  omega

/-! ### Exact Integer SM Gauge Charges for Eq. (6.8) (16 Weyl Fermions + Higgs) -/

/-- Exact integer-scaled SM gauge quantum numbers `(6 Y_f, 4 C_2(SU(2)_L)_f, 2 T_{3R,f})`
    for the 16 Weyl fermions of one generation (matching `E2_XIII_SMClosure.extracted6Y`
    ordering: `[nu_R, e_R, nu_L, e_L, u_R(3), d_R(3), u_L(3), d_L(3)]`). -/
def sm16Charges6Y : List Int :=
  [ 0, -6, -3, -3,  4, 4, 4,  -2, -2, -2,  1, 1, 1,  1, 1, 1 ]

/-- Exact `4 * C_2(SU(2)_L)` for the 7 multiplet species `(Q_L, d_R, u_R, H, L_L, e_R, N_R)`:
    `3` on doublets (`C_2 = 3/4`), `0` on singlets (`C_2 = 0`). -/
def species4C2 : List Int := [3, 0, 0, 3, 3, 0, 0]

/-- Exact `2 * T_{3R}` for `(Q_L, d_R, u_R, H, L_L, e_R, N_R)`. -/
def species2T3R : List Int := [0, -1, 1, 1, 0, -1, 1]

/-- **Exact One-Generation SM Hypercharge Anomaly Cancellation & Peter-Weyl Norm**:
    `Tr_16(6 Y) = 0` (gravitational/U(1) anomaly cancellation) and
    `Tr_16((6 Y)^2) = 120` (yielding `Tr_16(Y^2) = 10/3` and canonical `g_Y^2/g_2^2 = 3/5`). -/
theorem sm16_hypercharge_trace_identities :
    sm16Charges6Y.foldl (· + ·) 0 = 0
    ∧ (sm16Charges6Y.map fun y => y * y).foldl (· + ·) 0 = 120
    ∧ sm16Charges6Y.length = 16 := by
  decide

/-! ### Proposition 3.2: Exact CP-Even Pairwise Invariance & Chiral Volume Reversal on Z^3 -/

/-- Exact 3D integer vector (representing scaled vertices on `S^2_UV`). -/
structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

namespace Vec3

def sub (a b : Vec3) : Vec3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
def dot (a b : Vec3) : Int := a.x * b.x + a.y * b.y + a.z * b.z

/-- Improper CP mirror reflection across the `(x, z)` meridian plane (`phi -> -phi`). -/
def reflectY (v : Vec3) : Vec3 := ⟨v.x, -v.y, v.z⟩

/-- Exact signed chiral volume `6 * V_tet = det(v_d - v_Q, v_u - v_Q, v_H - v_Q)`. -/
def det3Vec (a b c : Vec3) : Int :=
  a.x * (b.y * c.z - b.z * c.y)
  - a.y * (b.x * c.z - b.z * c.x)
  + a.z * (b.x * c.y - b.y * c.x)

def chiralTetVolume (vQ vd vu vH : Vec3) : Int :=
  det3Vec (sub vd vQ) (sub vu vQ) (sub vH vQ)

end Vec3

/-- **Proposition 3.2a (Exact CP-Even Invariance of Every Pairwise Geodesic Dot Product)**:
    For ANY two vertices `a, b in Z^3`, `dot(reflectY a, reflectY b) = dot(a, b)`.
    Consequently, EVERY pairwise potential `V_pair({n_i . n_j})` (including Eq. 6.9)
    is strictly CP-even (`V_+ - V_- = 0` identically). -/
theorem prop3_pairwise_dot_cp_even (a b : Vec3) :
    Vec3.dot (Vec3.reflectY a) (Vec3.reflectY b) = Vec3.dot a b := by
  unfold Vec3.dot Vec3.reflectY
  dsimp only
  rw [Int.neg_mul_neg]

/-- **Proposition 3.2b (Exact Chiral Tetrahedron Volume Reversal under CP Reflection)**:
    For ANY four vertices `(v_Q, v_d, v_u, v_H) in (Z^3)^4`, reflecting all vertices
    under `reflectY` preserves all 6 pairwise dot products while strictly reversing the
    signed chiral volume: `V_tet(R_y v) = -V_tet(v)`. Hence any non-coplanar global
    minimum of a strictly CP-even pairwise potential comes in degenerate CP-conjugate
    pairs `+- V_tet` with opposite Jarlskog sign `J_CP -> -J_CP`. -/
theorem prop3_chiral_tet_volume_reverses (vQ vd vu vH : Vec3) :
    Vec3.chiralTetVolume (Vec3.reflectY vQ) (Vec3.reflectY vd) (Vec3.reflectY vu) (Vec3.reflectY vH)
      = -(Vec3.chiralTetVolume vQ vd vu vH) := by
  unfold Vec3.chiralTetVolume Vec3.det3Vec Vec3.sub Vec3.reflectY
  grind

end E2_XIV_FlavorHopfUnification
