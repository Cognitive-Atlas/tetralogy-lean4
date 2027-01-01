/-
  E2_XIII_SMClosure.PureAF32x32
  Autonomous formal verification for E2-XIII (Sections 3 & 4), instantiated directly
  on `canonicalFiniteSMContract` (100% self-contained, zero external dependencies,
  zero Mathlib, zero sorry, zero custom axioms, zero native_decide):
    1. Unconditional universal zero-leptoquark gauge protection: every inner gauge
       fluctuation A - A^o of A_F = C + H + M_3(C) has strictly zero quark-lepton block
       (hence Gamma_{dim6}^p = 0 identically).
    2. EXACT rank = 12 Standard Model gauge bosons (1 U(1)_Y + 3 SU(2)_L + 8 SU(3)_c)
       in Z[i]: BOTH linear independence (>= 12) AND exact spanning of every skew-Hermitian
       unimodular element `6 * (A - A^o) = smGaugeLinComb c` (<= 12).
    3. Exact 16 Standard Model hypercharges (scaled by 6):
         [0, -6, -3, -3, 4, 4, 4, -2, -2, -2, 1, 1, 1, 1, 1, 1],
       exact unimodularity Tr_{16}(6Y) = 0, exact C x M_3 cross-orthogonality = 0,
       exact Peter-Weyl weights Tr_C((6Y)^2) = 108 (9/10) and Tr_{M_3}((6Y)^2) = 12 (1/10),
       total Tr_{16}((6Y)^2) = 120 <=> Tr_{16}(Y^2) = 10/3.
    4. EXACT rank = 4 Hermitian Higgs doublet (Re H^0, Im H^0, Re H^+, Im H^+)
       from inner fluctuations a_R[D_F, b] + h.c.: BOTH linear independence (>= 4)
       AND exact spanning of every right-projected fluctuation (<= 4), symbolically
       for ALL Yukawas (yn, ye, yu, yd) with yn != 0 and zero leptoquark mixing.
-/
import E2_XIII_SMClosure.FiniteSMAlgebra
import E2_XIII_SMClosure.CanonicalAFContract

namespace E2_XIII_SMClosure


/-! ### 1. Universal & Unconditional Zero-Leptoquark & Skew-Hermiticity Protection -/

/-- For ANY certified FiniteSMAlgebraContract C and ANY a in A_F,
    the unimodular gauge fluctuation A + J A J^-1 = A - A^o has strictly
    ZERO quark-lepton transitions on H_p (=> Gamma_{dim6}^p = 0 identically). -/
theorem pure_AF_gauge_zero_leptoquarks (C : FiniteSMAlgebraContract) (a : AFElem) :
    ZeroLeptoquarks (Mat32.gaugeFluct a.rep32) := by
  intro i j h
  unfold Mat32.gaugeFluct Mat32.sub
  rw [C.h_rep_no_lq a i j h, C.h_opp_no_lq a i j h, GaussInt.sub_self]

/-- **Unconditional Zero-Leptoquark Gauge Protection (Autonomous E2-XIII Instance)**:
    Discharges the `FiniteSMAlgebraContract` hypothesis directly via `canonicalFiniteSMContract`! -/
theorem pure_AF_gauge_zero_leptoquarks_unconditional (a : AFElem) :
    ZeroLeptoquarks (Mat32.gaugeFluct a.rep32) :=
  pure_AF_gauge_zero_leptoquarks canonicalFiniteSMContract a

/-- Helper: predicate that an element a in A_F is skew-Hermitian (a^* = -a). -/
def IsSkewAF (a : AFElem) : Prop :=
  a.lam.conj = GaussInt.neg a.lam ∧
  a.q.dag = ⟨GaussInt.neg a.q.m00, GaussInt.neg a.q.m01, GaussInt.neg a.q.m10, GaussInt.neg a.q.m11⟩ ∧
  ∀ r c : Fin 3, (a.m c r).conj = GaussInt.neg (a.m r c)

/-- Slot-tag transposition symmetry of rep32Tag (proved once by kernel `decide`). -/
private def transposeTag : RepTag → RepTag
  | .zero    => .zero
  | .lam     => .lam
  | .lamConj => .lamConj
  | .q00     => .q00
  | .q01     => .q10
  | .q10     => .q01
  | .q11     => .q11
  | .m r c   => .m c r

private theorem rep32Tag_transpose :
    ∀ i j : Fin 32, rep32Tag j i = transposeTag (rep32Tag i j) := by
  decide

/-- Universal theorem: if a in A_F is skew-Hermitian, then both pi(a) and
    its gauge fluctuation A - A^o are strictly skew-Hermitian 32x32 matrices! -/
theorem rep32_skew_of_skew (a : AFElem) (h : IsSkewAF a) :
    ∀ i j : Fin 32, Mat32.dag a.rep32 i j = GaussInt.neg (a.rep32 i j) := by
  intro i j
  unfold Mat32.dag AFElem.rep32
  rw [rep32Tag_transpose i j]
  rcases h with ⟨hlam, hq, hm⟩
  have hq00 : a.q.m00.conj = GaussInt.neg a.q.m00 := congrArg Mat2.m00 hq
  have hq01 : a.q.m10.conj = GaussInt.neg a.q.m01 := congrArg Mat2.m01 hq
  have hq10 : a.q.m01.conj = GaussInt.neg a.q.m10 := congrArg Mat2.m10 hq
  have hq11 : a.q.m11.conj = GaussInt.neg a.q.m11 := congrArg Mat2.m11 hq
  cases htag : rep32Tag i j with
  | zero => ext <;> simp [transposeTag, evalRepTag, GaussInt.neg]
  | lam => simpa [transposeTag, evalRepTag] using hlam
  | lamConj =>
    have hlc : a.lam = GaussInt.neg a.lam.conj := by
      have hre := congrArg GaussInt.re hlam
      have him := congrArg GaussInt.im hlam
      simp only [GaussInt.conj_re, GaussInt.conj_im, GaussInt.neg] at hre him
      ext <;> simp [GaussInt.neg] <;> omega
    simpa [transposeTag, evalRepTag, GaussInt.conj_conj] using hlc
  | q00 => simpa [transposeTag, evalRepTag] using hq00
  | q01 => simpa [transposeTag, evalRepTag] using hq01
  | q10 => simpa [transposeTag, evalRepTag] using hq10
  | q11 => simpa [transposeTag, evalRepTag] using hq11
  | m r c => simpa [transposeTag, evalRepTag] using hm r c

theorem gaugeFluct_skew_of_skew (a : AFElem) (h : IsSkewAF a) :
    ∀ i j : Fin 32, Mat32.dag (Mat32.gaugeFluct a.rep32) i j = GaussInt.neg (Mat32.gaugeFluct a.rep32 i j) := by
  intro i j
  have h1 := rep32_skew_of_skew a h i j
  have h2 := rep32_skew_of_skew a h (Mat32.swapIdx j) (Mat32.swapIdx i)
  unfold Mat32.dag at h1 h2
  unfold Mat32.dag Mat32.gaugeFluct Mat32.sub Mat32.oppAction
  have h1re := congrArg GaussInt.re h1; have h1im := congrArg GaussInt.im h1
  have h2re := congrArg GaussInt.re h2; have h2im := congrArg GaussInt.im h2
  ext <;> simp [GaussInt.neg] at h1re h1im h2re h2im ⊢ <;> omega

/-! ### 2. Exact 12 SM Gauge Boson Generators in A_F over Z[i] -/

/-- U(1)_C component of 6*A_Y: lam = 3*i, q = 0, m = 0. -/
def genY6_C : AFElem := ⟨⟨0, 3⟩, Mat2.zero, Mat3.zero⟩

/-- U(1)_{M_3} component of 6*A_Y: lam = 0, q = 0, m = -i * I_3. -/
def genY6_M3 : AFElem := ⟨0, Mat2.zero, Mat3.scale (GaussInt.neg GaussInt.I) Mat3.id⟩

/-- Unimodular hypercharge generator scaled by 6: 6*A_Y = (3*i, 0, -i*I_3). -/
def genY6 : AFElem := ⟨⟨0, 3⟩, Mat2.zero, Mat3.scale (GaussInt.neg GaussInt.I) Mat3.id⟩

/-- Three SU(2)_L skew-Hermitian generators in H = Mat2.ofQuat. -/
def genSU2_1 : AFElem := ⟨0, Mat2.ofQuat 0 GaussInt.I, Mat3.zero⟩
def genSU2_2 : AFElem := ⟨0, Mat2.ofQuat 0 1, Mat3.zero⟩
def genSU2_3 : AFElem := ⟨0, Mat2.ofQuat GaussInt.I 0, Mat3.zero⟩

/-- Eight SU(3)_c skew-Hermitian Gell-Mann generators in M_3(C) over Z[i]
    (with g8 = i * sqrt(3) * lambda_8 = diag(i, i, -2i) strictly integer in Z[i]). -/
def gellMann (k : Nat) : Mat3 := fun i j =>
  match k, i.val, j.val with
  | 1, 0, 1 => GaussInt.I | 1, 1, 0 => GaussInt.I
  | 2, 0, 1 => 1          | 2, 1, 0 => GaussInt.neg 1
  | 3, 0, 0 => GaussInt.I | 3, 1, 1 => GaussInt.neg GaussInt.I
  | 4, 0, 2 => GaussInt.I | 4, 2, 0 => GaussInt.I
  | 5, 0, 2 => 1          | 5, 2, 0 => GaussInt.neg 1
  | 6, 1, 2 => GaussInt.I | 6, 2, 1 => GaussInt.I
  | 7, 1, 2 => 1          | 7, 2, 1 => GaussInt.neg 1
  | 8, 0, 0 => GaussInt.I | 8, 1, 1 => GaussInt.I | 8, 2, 2 => ⟨0, -2⟩
  | _, _, _ => 0

def genSU3 (k : Nat) : AFElem := ⟨0, Mat2.zero, gellMann k⟩

/-- Indexed family of all 12 SM gauge generators as AFElem elements. -/
def smGaugeAF (k : Fin 12) : AFElem :=
  match k.val with
  | 0  => genY6
  | 1  => genSU2_1
  | 2  => genSU2_2
  | 3  => genSU2_3
  | 4  => genSU3 1
  | 5  => genSU3 2
  | 6  => genSU3 3
  | 7  => genSU3 4
  | 8  => genSU3 5
  | 9  => genSU3 6
  | 10 => genSU3 7
  | _  => genSU3 8

/-- Exact 32x32 inner gauge fluctuation G_k = A_k - A_k^o of the k-th SM gauge boson. -/
def smGaugeMat (k : Fin 12) : Mat32 := Mat32.gaugeFluct (smGaugeAF k).rep32

/-- Every one of the 12 SM gauge bosons has strictly zero leptoquark transitions! -/
theorem sm_12_bosons_zero_leptoquarks (C : FiniteSMAlgebraContract) (k : Fin 12) :
    ZeroLeptoquarks (smGaugeMat k) :=
  pure_AF_gauge_zero_leptoquarks C (smGaugeAF k)

private theorem sm_12_skew_lam :
    ∀ k : Fin 12, (smGaugeAF k).lam.conj = GaussInt.neg (smGaugeAF k).lam := by decide

private theorem sm_12_skew_q :
    ∀ k : Fin 12, (smGaugeAF k).q.dag =
      ⟨GaussInt.neg (smGaugeAF k).q.m00, GaussInt.neg (smGaugeAF k).q.m01,
       GaussInt.neg (smGaugeAF k).q.m10, GaussInt.neg (smGaugeAF k).q.m11⟩ := by decide

private theorem sm_12_skew_m :
    ∀ k : Fin 12, ∀ r c : Fin 3, ((smGaugeAF k).m c r).conj = GaussInt.neg ((smGaugeAF k).m r c) := by decide

/-- Every one of the 12 SM gauge generators is skew-Hermitian in A_F, hence its 32x32 fluctuation is skew-Hermitian! -/
theorem sm_12_bosons_skew_AF (k : Fin 12) : IsSkewAF (smGaugeAF k) :=
  ⟨sm_12_skew_lam k, sm_12_skew_q k, sm_12_skew_m k⟩

theorem sm_12_bosons_skew_hermitian (k : Fin 12) :
    ∀ i j : Fin 32, Mat32.dag (smGaugeMat k) i j = GaussInt.neg (smGaugeMat k i j) :=
  gaugeFluct_skew_of_skew (smGaugeAF k) (sm_12_bosons_skew_AF k)

/-- Linear combination of the 12 SM gauge matrices with integer coefficients c : Fin 12 -> Int. -/
def smGaugeLinComb (c : Fin 12 → Int) : Mat32 := fun i j =>
  GaussInt.scaleInt (c ⟨0, by decide⟩) (smGaugeMat ⟨0, by decide⟩ i j) +
  GaussInt.scaleInt (c ⟨1, by decide⟩) (smGaugeMat ⟨1, by decide⟩ i j) +
  GaussInt.scaleInt (c ⟨2, by decide⟩) (smGaugeMat ⟨2, by decide⟩ i j) +
  GaussInt.scaleInt (c ⟨3, by decide⟩) (smGaugeMat ⟨3, by decide⟩ i j) +
  GaussInt.scaleInt (c ⟨4, by decide⟩) (smGaugeMat ⟨4, by decide⟩ i j) +
  GaussInt.scaleInt (c ⟨5, by decide⟩) (smGaugeMat ⟨5, by decide⟩ i j) +
  GaussInt.scaleInt (c ⟨6, by decide⟩) (smGaugeMat ⟨6, by decide⟩ i j) +
  GaussInt.scaleInt (c ⟨7, by decide⟩) (smGaugeMat ⟨7, by decide⟩ i j) +
  GaussInt.scaleInt (c ⟨8, by decide⟩) (smGaugeMat ⟨8, by decide⟩ i j) +
  GaussInt.scaleInt (c ⟨9, by decide⟩) (smGaugeMat ⟨9, by decide⟩ i j) +
  GaussInt.scaleInt (c ⟨10, by decide⟩) (smGaugeMat ⟨10, by decide⟩ i j) +
  GaussInt.scaleInt (c ⟨11, by decide⟩) (smGaugeMat ⟨11, by decide⟩ i j)

/-- Exact entry evaluation helper for the 12 isolating witness coordinates on H_p (proved by kernel `decide`). -/
private theorem witness_entries_re_im :
    (List.finRange 12).map (fun k => (smGaugeMat k ⟨1, by decide⟩ ⟨1, by decide⟩).im) = [-6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    (List.finRange 12).map (fun k => (smGaugeMat k ⟨2, by decide⟩ ⟨2, by decide⟩).im) = [-3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    (List.finRange 12).map (fun k => (smGaugeMat k ⟨2, by decide⟩ ⟨3, by decide⟩).im) = [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    (List.finRange 12).map (fun k => (smGaugeMat k ⟨2, by decide⟩ ⟨3, by decide⟩).re) = [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    (List.finRange 12).map (fun k => (smGaugeMat k ⟨4, by decide⟩ ⟨5, by decide⟩).im) = [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0] ∧
    (List.finRange 12).map (fun k => (smGaugeMat k ⟨4, by decide⟩ ⟨5, by decide⟩).re) = [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ∧
    (List.finRange 12).map (fun k => (smGaugeMat k ⟨4, by decide⟩ ⟨6, by decide⟩).im) = [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0] ∧
    (List.finRange 12).map (fun k => (smGaugeMat k ⟨4, by decide⟩ ⟨6, by decide⟩).re) = [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] ∧
    (List.finRange 12).map (fun k => (smGaugeMat k ⟨5, by decide⟩ ⟨6, by decide⟩).im) = [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0] ∧
    (List.finRange 12).map (fun k => (smGaugeMat k ⟨5, by decide⟩ ⟨6, by decide⟩).re) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] ∧
    (List.finRange 12).map (fun k => (smGaugeMat k ⟨6, by decide⟩ ⟨6, by decide⟩).im) = [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] ∧
    (List.finRange 12).map (fun k => (smGaugeMat k ⟨4, by decide⟩ ⟨4, by decide⟩).im) = [4, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1] := by
  decide

private theorem finRange12_eq :
    List.finRange 12 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
       ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
       ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩] := by
  decide

private theorem linComb_im_eq (c : Fin 12 → Int) (i j : Fin 32)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Int)
    (hv : (List.finRange 12).map (fun k => (smGaugeMat k i j).im) =
          [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11])
    (h0 : (smGaugeLinComb c i j).im = 0) :
    c ⟨0, by decide⟩ * v0 + c ⟨1, by decide⟩ * v1 + c ⟨2, by decide⟩ * v2 +
    c ⟨3, by decide⟩ * v3 + c ⟨4, by decide⟩ * v4 + c ⟨5, by decide⟩ * v5 +
    c ⟨6, by decide⟩ * v6 + c ⟨7, by decide⟩ * v7 + c ⟨8, by decide⟩ * v8 +
    c ⟨9, by decide⟩ * v9 + c ⟨10, by decide⟩ * v10 + c ⟨11, by decide⟩ * v11 = 0 := by
  rw [finRange12_eq] at hv
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv
  rcases hv with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩
  unfold smGaugeLinComb at h0
  simp only [GaussInt.add_im, GaussInt.scaleInt_im] at h0
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] at h0
  exact h0

private theorem linComb_re_eq (c : Fin 12 → Int) (i j : Fin 32)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : Int)
    (hv : (List.finRange 12).map (fun k => (smGaugeMat k i j).re) =
          [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11])
    (h0 : (smGaugeLinComb c i j).re = 0) :
    c ⟨0, by decide⟩ * v0 + c ⟨1, by decide⟩ * v1 + c ⟨2, by decide⟩ * v2 +
    c ⟨3, by decide⟩ * v3 + c ⟨4, by decide⟩ * v4 + c ⟨5, by decide⟩ * v5 +
    c ⟨6, by decide⟩ * v6 + c ⟨7, by decide⟩ * v7 + c ⟨8, by decide⟩ * v8 +
    c ⟨9, by decide⟩ * v9 + c ⟨10, by decide⟩ * v10 + c ⟨11, by decide⟩ * v11 = 0 := by
  rw [finRange12_eq] at hv
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv
  rcases hv with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩
  unfold smGaugeLinComb at h0
  simp only [GaussInt.add_re, GaussInt.scaleInt_re] at h0
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] at h0
  exact h0

/-- EXACT LINEAR INDEPENDENCE OF ALL 12 SM GAUGE BOSONS (1 + 3 + 8 = 12):
    If sum_{k<12} c_k G_k = 0 entrywise on 32x32 H_F, then c_k = 0 for all k < 12! -/
theorem sm_12_bosons_linearly_independent (c : Fin 12 → Int)
    (hzero : Mat32.matEq (smGaugeLinComb c) Mat32.zero) :
    ∀ k : Fin 12, c k = 0 := by
  have w := witness_entries_re_im
  have e11   := linComb_im_eq c ⟨1, by decide⟩ ⟨1, by decide⟩ (-6) 0 0 0 0 0 0 0 0 0 0 0 w.1 (congrArg GaussInt.im (hzero ⟨1, by decide⟩ ⟨1, by decide⟩))
  have e22   := linComb_im_eq c ⟨2, by decide⟩ ⟨2, by decide⟩ (-3) 0 0 1 0 0 0 0 0 0 0 0 w.2.1 (congrArg GaussInt.im (hzero ⟨2, by decide⟩ ⟨2, by decide⟩))
  have e23im := linComb_im_eq c ⟨2, by decide⟩ ⟨3, by decide⟩ 0 1 0 0 0 0 0 0 0 0 0 0 w.2.2.1 (congrArg GaussInt.im (hzero ⟨2, by decide⟩ ⟨3, by decide⟩))
  have e23re := linComb_re_eq c ⟨2, by decide⟩ ⟨3, by decide⟩ 0 0 1 0 0 0 0 0 0 0 0 0 w.2.2.2.1 (congrArg GaussInt.re (hzero ⟨2, by decide⟩ ⟨3, by decide⟩))
  have e45im := linComb_im_eq c ⟨4, by decide⟩ ⟨5, by decide⟩ 0 0 0 0 (-1) 0 0 0 0 0 0 0 w.2.2.2.2.1 (congrArg GaussInt.im (hzero ⟨4, by decide⟩ ⟨5, by decide⟩))
  have e45re := linComb_re_eq c ⟨4, by decide⟩ ⟨5, by decide⟩ 0 0 0 0 0 1 0 0 0 0 0 0 w.2.2.2.2.2.1 (congrArg GaussInt.re (hzero ⟨4, by decide⟩ ⟨5, by decide⟩))
  have e46im := linComb_im_eq c ⟨4, by decide⟩ ⟨6, by decide⟩ 0 0 0 0 0 0 0 (-1) 0 0 0 0 w.2.2.2.2.2.2.1 (congrArg GaussInt.im (hzero ⟨4, by decide⟩ ⟨6, by decide⟩))
  have e46re := linComb_re_eq c ⟨4, by decide⟩ ⟨6, by decide⟩ 0 0 0 0 0 0 0 0 1 0 0 0 w.2.2.2.2.2.2.2.1 (congrArg GaussInt.re (hzero ⟨4, by decide⟩ ⟨6, by decide⟩))
  have e56im := linComb_im_eq c ⟨5, by decide⟩ ⟨6, by decide⟩ 0 0 0 0 0 0 0 0 0 (-1) 0 0 w.2.2.2.2.2.2.2.2.1 (congrArg GaussInt.im (hzero ⟨5, by decide⟩ ⟨6, by decide⟩))
  have e56re := linComb_re_eq c ⟨5, by decide⟩ ⟨6, by decide⟩ 0 0 0 0 0 0 0 0 0 0 1 0 w.2.2.2.2.2.2.2.2.2.1 (congrArg GaussInt.re (hzero ⟨5, by decide⟩ ⟨6, by decide⟩))
  have e66im := linComb_im_eq c ⟨6, by decide⟩ ⟨6, by decide⟩ 4 0 0 0 0 0 0 0 0 0 0 2 w.2.2.2.2.2.2.2.2.2.2.1 (congrArg GaussInt.im (hzero ⟨6, by decide⟩ ⟨6, by decide⟩))
  have e44im := linComb_im_eq c ⟨4, by decide⟩ ⟨4, by decide⟩ 4 0 0 0 0 0 (-1) 0 0 0 0 (-1) w.2.2.2.2.2.2.2.2.2.2.2 (congrArg GaussInt.im (hzero ⟨4, by decide⟩ ⟨4, by decide⟩))
  intro k
  match k with
  | ⟨0, _⟩  => omega
  | ⟨1, _⟩  => omega
  | ⟨2, _⟩  => omega
  | ⟨3, _⟩  => omega
  | ⟨4, _⟩  => omega
  | ⟨5, _⟩  => omega
  | ⟨6, _⟩  => omega
  | ⟨7, _⟩  => omega
  | ⟨8, _⟩  => omega
  | ⟨9, _⟩  => omega
  | ⟨10, _⟩ => omega
  | ⟨11, _⟩ => omega

/-! ### 3. Exact 16 Standard Model Hypercharges, Unimodularity, Orthogonality & 10/3 Normalization -/

def expected6Y : List Int := [0, -6, -3, -3, 4, 4, 4, -2, -2, -2, 1, 1, 1, 1, 1, 1]

def extracted6Y : List Int :=
  (List.finRange 16).map (fun i => (Mat32.gaugeFluct genY6.rep32 ⟨i.val, by omega⟩ ⟨i.val, by omega⟩).im)

def extracted6Y_C : List Int :=
  (List.finRange 16).map (fun i => (Mat32.gaugeFluct genY6_C.rep32 ⟨i.val, by omega⟩ ⟨i.val, by omega⟩).im)

def extracted6Y_M3 : List Int :=
  (List.finRange 16).map (fun i => (Mat32.gaugeFluct genY6_M3.rep32 ⟨i.val, by omega⟩ ⟨i.val, by omega⟩).im)

theorem exact_16_SM_hypercharges :
    extracted6Y = expected6Y ∧
    (∀ i j : Fin 16, i ≠ j → Mat32.gaugeFluct genY6.rep32 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = 0) ∧
    (∀ i : Fin 16, (Mat32.gaugeFluct genY6.rep32 ⟨i.val, by omega⟩ ⟨i.val, by omega⟩).re = 0) := by
  decide

theorem exact_hypercharge_normalization_and_orthogonality :
    extracted6Y.foldl (· + ·) 0 = 0 ∧
    (List.zipWith (· * ·) extracted6Y_C extracted6Y_M3).foldl (· + ·) 0 = 0 ∧
    (extracted6Y_C.map (fun x => x * x)).foldl (· + ·) 0 = 108 ∧
    (extracted6Y_M3.map (fun x => x * x)).foldl (· + ·) 0 = 12 ∧
    (extracted6Y.map (fun x => x * x)).foldl (· + ·) 0 = 120 := by
  decide

/-! ### 4. Exact 4-Real-Dimensional Hermitian Higgs Doublet (Symbolic Yukawas) -/

def projRightAF : AFElem := ⟨1, Mat2.zero, Mat3.zero⟩

def higgsQuatAF (k : Fin 4) : AFElem :=
  match k.val with
  | 0 => ⟨0, Mat2.ofQuat 1 0, Mat3.zero⟩
  | 1 => ⟨0, Mat2.ofQuat GaussInt.I 0, Mat3.zero⟩
  | 2 => ⟨0, Mat2.ofQuat 0 1, Mat3.zero⟩
  | _ => ⟨0, Mat2.ofQuat 0 GaussInt.I, Mat3.zero⟩

def higgsMode (yn ye yu yd : Int) (k : Fin 4) : Mat32 :=
  let X := Mat32.mul projRightAF.rep32 (Mat32.comm (diracDF yn ye yu yd) (higgsQuatAF k).rep32)
  Mat32.add X (Mat32.dag X)

theorem higgs_mode_hermitian (yn ye yu yd : Int) (k : Fin 4) :
    Mat32.matEq (Mat32.dag (higgsMode yn ye yu yd k)) (higgsMode yn ye yu yd k) := by
  intro i j
  unfold higgsMode Mat32.dag Mat32.add
  ext <;> simp <;> omega

def higgsLinComb (yn ye yu yd : Int) (c : Fin 4 → Int) : Mat32 := fun i j =>
  GaussInt.scaleInt (c ⟨0, by decide⟩) (higgsMode yn ye yu yd ⟨0, by decide⟩ i j) +
  GaussInt.scaleInt (c ⟨1, by decide⟩) (higgsMode yn ye yu yd ⟨1, by decide⟩ i j) +
  GaussInt.scaleInt (c ⟨2, by decide⟩) (higgsMode yn ye yu yd ⟨2, by decide⟩ i j) +
  GaussInt.scaleInt (c ⟨3, by decide⟩) (higgsMode yn ye yu yd ⟨3, by decide⟩ i j)

private theorem tag_row0_proj : ∀ r : Fin 32, r ≠ ⟨0, by decide⟩ → rep32Tag ⟨0, by decide⟩ r = .zero := by decide
private theorem tag_row2_qonly : ∀ r : Fin 32, rep32Tag ⟨2, by decide⟩ r = .zero ∨ rep32Tag ⟨2, by decide⟩ r = .q00 ∨ rep32Tag ⟨2, by decide⟩ r = .q01 := by decide
private theorem tag_row3_qonly : ∀ r : Fin 32, rep32Tag ⟨3, by decide⟩ r = .zero ∨ rep32Tag ⟨3, by decide⟩ r = .q10 ∨ rep32Tag ⟨3, by decide⟩ r = .q11 := by decide
private theorem tag_df_row0 : ∀ r : Fin 32, r ≠ ⟨2, by decide⟩ → dfTag ⟨0, by decide⟩ r = .zero := by decide
private theorem tag_df_ql_zero : ∀ a b : Fin 32, ((a.val < 4 ∧ 4 ≤ b.val ∧ b.val < 16) ∨ (4 ≤ a.val ∧ a.val < 16 ∧ b.val < 4)) → dfTag a b = .zero := by decide
private theorem tag_df_block_zero : ∀ a b : Fin 32, (a.val < 16 ∧ 16 ≤ b.val) ∨ (16 ≤ a.val ∧ b.val < 16) → dfTag a b = .zero := by decide
private theorem tag_rep_ql_zero : ∀ a b : Fin 32, ((a.val < 4 ∧ 4 ≤ b.val ∧ b.val < 16) ∨ (4 ≤ a.val ∧ a.val < 16 ∧ b.val < 4)) → rep32Tag a b = .zero := by decide
private theorem tag_rep_block_zero : ∀ a b : Fin 32, (a.val < 16 ∧ 16 ≤ b.val) ∨ (16 ≤ a.val ∧ b.val < 16) → rep32Tag a b = .zero := by decide
private theorem tag_projRight_offdiag : ∀ a b : Fin 32, a ≠ b → projRightAF.rep32 a b = 0 := by decide

private theorem projRight_mul_DF_comm_lepton (yn ye yu yd : Int) (k : Fin 4) :
    let X := Mat32.mul projRightAF.rep32 (Mat32.comm (diracDF yn ye yu yd) (higgsQuatAF k).rep32)
    X ⟨0, by decide⟩ ⟨2, by decide⟩ = GaussInt.ofInt yn * (higgsQuatAF k).q.m00 ∧
    X ⟨0, by decide⟩ ⟨3, by decide⟩ = GaussInt.ofInt yn * (higgsQuatAF k).q.m01 ∧
    X ⟨2, by decide⟩ ⟨0, by decide⟩ = 0 ∧
    X ⟨3, by decide⟩ ⟨0, by decide⟩ = 0 := by
  dsimp only
  have hrow0 : ∀ m : Mat32, ∀ j : Fin 32, Mat32.mul projRightAF.rep32 m ⟨0, by decide⟩ j = m ⟨0, by decide⟩ j := by
    intro m j; unfold Mat32.mul
    rw [Mat32.sumFin32_single _ ⟨0, by decide⟩]
    · unfold projRightAF AFElem.rep32; simp [rep32Tag, evalRepTag, GaussInt.one_mul]
    · intro r hr; unfold AFElem.rep32; rw [tag_row0_proj r hr]; simp [evalRepTag, GaussInt.zero_mul]
  have hrow2 : ∀ m : Mat32, ∀ j : Fin 32, Mat32.mul projRightAF.rep32 m ⟨2, by decide⟩ j = 0 := by
    intro m j; unfold Mat32.mul; apply Mat32.sumFin32_zero; intro r
    unfold projRightAF AFElem.rep32
    rcases tag_row2_qonly r with h | h | h <;> rw [h] <;> simp [evalRepTag, Mat2.zero, GaussInt.zero_mul]
  have hrow3 : ∀ m : Mat32, ∀ j : Fin 32, Mat32.mul projRightAF.rep32 m ⟨3, by decide⟩ j = 0 := by
    intro m j; unfold Mat32.mul; apply Mat32.sumFin32_zero; intro r
    unfold projRightAF AFElem.rep32
    rcases tag_row3_qonly r with h | h | h <;> rw [h] <;> simp [evalRepTag, Mat2.zero, GaussInt.zero_mul]
  have hb_row0 : ∀ r : Fin 32, (higgsQuatAF k).rep32 ⟨0, by decide⟩ r = 0 := by
    intro r
    by_cases hr : r = ⟨0, by decide⟩
    · subst hr; match k with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl
    · unfold AFElem.rep32; rw [tag_row0_proj r hr]; rfl
  have hcomm0 : ∀ j : Fin 32,
      Mat32.comm (diracDF yn ye yu yd) (higgsQuatAF k).rep32 ⟨0, by decide⟩ j
      = GaussInt.ofInt yn * (higgsQuatAF k).rep32 ⟨2, by decide⟩ j := by
    intro j; unfold Mat32.comm Mat32.sub Mat32.mul
    have hL : Mat32.sumFin32 (fun r => diracDF yn ye yu yd ⟨0, by decide⟩ r * (higgsQuatAF k).rep32 r j)
            = GaussInt.ofInt yn * (higgsQuatAF k).rep32 ⟨2, by decide⟩ j := by
      rw [Mat32.sumFin32_single _ ⟨2, by decide⟩]
      · unfold diracDF; simp [dfTag, evalDFTag]
      · intro r hr; unfold diracDF; rw [tag_df_row0 r hr]; simp [evalDFTag, GaussInt.zero_mul]
    have hR : Mat32.sumFin32 (fun r => (higgsQuatAF k).rep32 ⟨0, by decide⟩ r * diracDF yn ye yu yd r j) = 0 := by
      apply Mat32.sumFin32_zero; intro r; rw [hb_row0 r, GaussInt.zero_mul]
    rw [hL, hR]; ext <;> simp
  refine ⟨?_, ?_, hrow2 _ _, hrow3 _ _⟩
  · rw [hrow0, hcomm0]; unfold AFElem.rep32; simp [rep32Tag, evalRepTag]
  · rw [hrow0, hcomm0]; unfold AFElem.rep32; simp [rep32Tag, evalRepTag]

/-- EXACT RANK-4 HIGGS DOUBLET THEOREM (Symbolic Yukawas):
    For ALL Yukawas (yn, ye, yu, yd) with yn != 0, the 4 Hermitian Higgs inner fluctuations
    (Re H^0, Im H^0, Re H^+, Im H^+) are strictly linearly independent over Z (rank = 4)! -/
theorem higgs_doublet_exact_rank_4 (yn ye yu yd : Int) (hyn : yn ≠ 0) (c : Fin 4 → Int)
    (hzero : Mat32.matEq (higgsLinComb yn ye yu yd c) Mat32.zero) :
    ∀ k : Fin 4, c k = 0 := by
  have hev := fun k : Fin 4 => projRight_mul_DF_comm_lepton yn ye yu yd k
  have hmode02 : ∀ k : Fin 4, higgsMode yn ye yu yd k ⟨0, by decide⟩ ⟨2, by decide⟩
                            = GaussInt.ofInt yn * (higgsQuatAF k).q.m00 := by
    intro k; unfold higgsMode Mat32.add Mat32.dag
    have hk := hev k
    rw [hk.1, hk.2.2.1]; ext <;> simp
  have hmode03 : ∀ k : Fin 4, higgsMode yn ye yu yd k ⟨0, by decide⟩ ⟨3, by decide⟩
                            = GaussInt.ofInt yn * (higgsQuatAF k).q.m01 := by
    intro k; unfold higgsMode Mat32.add Mat32.dag
    have hk := hev k
    rw [hk.2.1, hk.2.2.2]; ext <;> simp
  have h02 := hzero ⟨0, by decide⟩ ⟨2, by decide⟩
  have h03 := hzero ⟨0, by decide⟩ ⟨3, by decide⟩
  unfold higgsLinComb Mat32.zero at h02 h03
  rw [hmode02 ⟨0, by decide⟩, hmode02 ⟨1, by decide⟩, hmode02 ⟨2, by decide⟩, hmode02 ⟨3, by decide⟩] at h02
  rw [hmode03 ⟨0, by decide⟩, hmode03 ⟨1, by decide⟩, hmode03 ⟨2, by decide⟩, hmode03 ⟨3, by decide⟩] at h03
  have h02re : c ⟨0, by decide⟩ * yn = 0 := by
    have h := congrArg GaussInt.re h02
    simp only [higgsQuatAF, Mat2.ofQuat, GaussInt.ofInt, GaussInt.add_re, GaussInt.scaleInt_re,
               GaussInt.mul_re, GaussInt.one_re, GaussInt.one_im, GaussInt.zero_re, GaussInt.zero_im,
               GaussInt.I_re, GaussInt.I_im, Int.mul_zero, Int.mul_one, Int.sub_zero, Int.add_zero] at h
    exact h
  have h02im : c ⟨1, by decide⟩ * yn = 0 := by
    have h := congrArg GaussInt.im h02
    simp only [higgsQuatAF, Mat2.ofQuat, GaussInt.ofInt, GaussInt.add_im, GaussInt.scaleInt_im,
               GaussInt.mul_im, GaussInt.one_re, GaussInt.one_im, GaussInt.zero_re, GaussInt.zero_im,
               GaussInt.I_re, GaussInt.I_im, Int.mul_zero, Int.mul_one, Int.add_zero, Int.zero_add] at h
    exact h
  have h03re : c ⟨2, by decide⟩ * yn = 0 := by
    have h := congrArg GaussInt.re h03
    simp only [higgsQuatAF, Mat2.ofQuat, GaussInt.ofInt, GaussInt.add_re, GaussInt.scaleInt_re,
               GaussInt.mul_re, GaussInt.one_re, GaussInt.one_im, GaussInt.zero_re, GaussInt.zero_im,
               GaussInt.I_re, GaussInt.I_im, Int.mul_zero, Int.mul_one, Int.sub_zero, Int.add_zero, Int.zero_add] at h
    exact h
  have h03im : c ⟨3, by decide⟩ * yn = 0 := by
    have h := congrArg GaussInt.im h03
    simp only [higgsQuatAF, Mat2.ofQuat, GaussInt.ofInt, GaussInt.add_im, GaussInt.scaleInt_im,
               GaussInt.mul_im, GaussInt.one_re, GaussInt.one_im, GaussInt.zero_re, GaussInt.zero_im,
               GaussInt.I_re, GaussInt.I_im, Int.mul_zero, Int.mul_one, Int.add_zero, Int.zero_add] at h
    exact h
  have hc0 : c ⟨0, by decide⟩ = 0 := (Int.mul_eq_zero.mp h02re).resolve_right hyn
  have hc1 : c ⟨1, by decide⟩ = 0 := (Int.mul_eq_zero.mp h02im).resolve_right hyn
  have hc2 : c ⟨2, by decide⟩ = 0 := (Int.mul_eq_zero.mp h03re).resolve_right hyn
  have hc3 : c ⟨3, by decide⟩ = 0 := (Int.mul_eq_zero.mp h03im).resolve_right hyn
  intro k
  match k with
  | ⟨0, _⟩ => exact hc0
  | ⟨1, _⟩ => exact hc1
  | ⟨2, _⟩ => exact hc2
  | ⟨3, _⟩ => exact hc3

/-- Exact ZeroLeptoquarks protection for every Hermitian Higgs doublet mode! -/
theorem higgs_mode_zero_leptoquarks (yn ye yu yd : Int) (k : Fin 4) :
    ZeroLeptoquarks (higgsMode yn ye yu yd k) := by
  have hX_ql : ∀ i j : Fin 32,
      ((i.val < 4 ∧ 4 ≤ j.val ∧ j.val < 16) ∨ (4 ≤ i.val ∧ i.val < 16 ∧ j.val < 4)) →
      Mat32.mul projRightAF.rep32 (Mat32.comm (diracDF yn ye yu yd) (higgsQuatAF k).rep32) i j = 0 := by
    have hDF_ql : ZeroLeptoquarks (diracDF yn ye yu yd) := by
      intro a b h; unfold diracDF; rw [tag_df_ql_zero a b h]; rfl
    have hDF_block : ∀ a b : Fin 32, (a.val < 16 ∧ 16 ≤ b.val) ∨ (16 ≤ a.val ∧ b.val < 16) → diracDF yn ye yu yd a b = 0 := by
      intro a b h; unfold diracDF; rw [tag_df_block_zero a b h]; rfl
    have hQ_ql : ZeroLeptoquarks (higgsQuatAF k).rep32 := by
      intro a b h; unfold AFElem.rep32; rw [tag_rep_ql_zero a b h]; rfl
    have hQ_block : ∀ a b : Fin 32, (a.val < 16 ∧ 16 ≤ b.val) ∨ (16 ≤ a.val ∧ b.val < 16) → (higgsQuatAF k).rep32 a b = 0 := by
      intro a b h; unfold AFElem.rep32; rw [tag_rep_block_zero a b h]; rfl
    intro i j h
    unfold Mat32.mul
    rw [Mat32.sumFin32_single _ i (fun r hr => by rw [tag_projRight_offdiag i r (fun heq => hr heq.symm), GaussInt.zero_mul])]
    suffices hc : Mat32.comm (diracDF yn ye yu yd) (higgsQuatAF k).rep32 i j = 0 by rw [hc, GaussInt.mul_zero]
    unfold Mat32.comm Mat32.sub Mat32.mul
    have hL : Mat32.sumFin32 (fun r => diracDF yn ye yu yd i r * (higgsQuatAF k).rep32 r j) = 0 := by
      apply Mat32.sumFin32_zero; intro r
      rcases h with ⟨hi4, hj4, hj16⟩ | ⟨hi4, hi16, hj4⟩
      · by_cases hr16 : r.val < 16
        · by_cases hr4 : r.val < 4
          · rw [hQ_ql r j (Or.inl ⟨hr4, hj4, hj16⟩), GaussInt.mul_zero]
          · rw [hDF_ql i r (Or.inl ⟨hi4, by omega, hr16⟩), GaussInt.zero_mul]
        · rw [hDF_block i r (Or.inl ⟨by omega, by omega⟩), GaussInt.zero_mul]
      · by_cases hr16 : r.val < 16
        · by_cases hr4 : r.val < 4
          · rw [hDF_ql i r (Or.inr ⟨hi4, hi16, hr4⟩), GaussInt.zero_mul]
          · rw [hQ_ql r j (Or.inr ⟨by omega, hr16, hj4⟩), GaussInt.mul_zero]
        · rw [hDF_block i r (Or.inl ⟨by omega, by omega⟩), GaussInt.zero_mul]
    have hR : Mat32.sumFin32 (fun r => (higgsQuatAF k).rep32 i r * diracDF yn ye yu yd r j) = 0 := by
      apply Mat32.sumFin32_zero; intro r
      rcases h with ⟨hi4, hj4, hj16⟩ | ⟨hi4, hi16, hj4⟩
      · by_cases hr16 : r.val < 16
        · by_cases hr4 : r.val < 4
          · rw [hDF_ql r j (Or.inl ⟨hr4, hj4, hj16⟩), GaussInt.mul_zero]
          · rw [hQ_ql i r (Or.inl ⟨hi4, by omega, hr16⟩), GaussInt.zero_mul]
        · rw [hQ_block i r (Or.inl ⟨by omega, by omega⟩), GaussInt.zero_mul]
      · by_cases hr16 : r.val < 16
        · by_cases hr4 : r.val < 4
          · rw [hQ_ql i r (Or.inr ⟨hi4, hi16, hr4⟩), GaussInt.zero_mul]
          · rw [hDF_ql r j (Or.inr ⟨by omega, hr16, hj4⟩), GaussInt.mul_zero]
        · rw [hQ_block i r (Or.inl ⟨by omega, by omega⟩), GaussInt.zero_mul]
    rw [hL, hR, GaussInt.sub_self]
  intro i j h
  unfold higgsMode Mat32.add Mat32.dag
  have h1 := hX_ql i j h
  have h2 := hX_ql j i (by rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩; exact Or.inr ⟨b, c, a⟩; exact Or.inl ⟨c, a, b⟩)
  rw [h1, h2]; ext <;> simp

/-! ### 5. Exact Upper Rank Bounds: Rank(SM Gauge) = 12 AND Rank(Higgs Doublet) = 4 -/

/-- Unconditional zero-leptoquark certificate for all 12 SM gauge bosons. -/
theorem sm_12_bosons_zero_leptoquarks_unconditional (k : Fin 12) :
    ZeroLeptoquarks (smGaugeMat k) :=
  sm_12_bosons_zero_leptoquarks canonicalFiniteSMContract k

/-- Skew-Hermitian unimodular element of `u(A_F) = u(1) + su(2) + u(3)` with
    unimodularity `Tr_{H_pbar}(A) = 0` (`a.lam.im + Tr_im(a.m) = 0`) and quaternion
    `a.q in su(2)` (`a.q = Mat2.ofQuat ⟨0, q3⟩ ⟨q2, q1⟩`). -/
def IsSkewUnimodularAF (a : AFElem) : Prop :=
  a.lam.re = 0
  ∧ (∃ q1 q2 q3 : Int, a.q = Mat2.ofQuat ⟨0, q3⟩ ⟨q2, q1⟩)
  ∧ (∀ r c : Fin 3, (a.m c r).conj = GaussInt.neg (a.m r c))
  ∧ a.lam.im + (a.m 0 0).im + (a.m 1 1).im + (a.m 2 2).im = 0

/-- Exact integer expansion coefficients `c : Fin 12 -> Int` expressing `6 * a`
    in the 12-boson SM basis `smGaugeAF`. -/
def smGaugeCoeffs (a : AFElem) : Fin 12 → Int := fun k =>
  match k.val with
  | 0  => 2 * a.lam.im
  | 1  => 6 * a.q.m01.im
  | 2  => 6 * a.q.m01.re
  | 3  => 6 * a.q.m00.im
  | 4  => 6 * (a.m 0 1).im
  | 5  => 6 * (a.m 0 1).re
  | 6  => 3 * ((a.m 0 0).im - (a.m 1 1).im)
  | 7  => 6 * (a.m 0 2).im
  | 8  => 6 * (a.m 0 2).re
  | 9  => 6 * (a.m 1 2).im
  | 10 => 6 * (a.m 1 2).re
  | _  => -(3 * (a.m 2 2).im + a.lam.im)

private def sumRepTag12 (c : Fin 12 → Int) (t : RepTag) : GaussInt :=
  GaussInt.scaleInt (c ⟨0, by decide⟩) (evalRepTag (smGaugeAF ⟨0, by decide⟩) t) +
  GaussInt.scaleInt (c ⟨1, by decide⟩) (evalRepTag (smGaugeAF ⟨1, by decide⟩) t) +
  GaussInt.scaleInt (c ⟨2, by decide⟩) (evalRepTag (smGaugeAF ⟨2, by decide⟩) t) +
  GaussInt.scaleInt (c ⟨3, by decide⟩) (evalRepTag (smGaugeAF ⟨3, by decide⟩) t) +
  GaussInt.scaleInt (c ⟨4, by decide⟩) (evalRepTag (smGaugeAF ⟨4, by decide⟩) t) +
  GaussInt.scaleInt (c ⟨5, by decide⟩) (evalRepTag (smGaugeAF ⟨5, by decide⟩) t) +
  GaussInt.scaleInt (c ⟨6, by decide⟩) (evalRepTag (smGaugeAF ⟨6, by decide⟩) t) +
  GaussInt.scaleInt (c ⟨7, by decide⟩) (evalRepTag (smGaugeAF ⟨7, by decide⟩) t) +
  GaussInt.scaleInt (c ⟨8, by decide⟩) (evalRepTag (smGaugeAF ⟨8, by decide⟩) t) +
  GaussInt.scaleInt (c ⟨9, by decide⟩) (evalRepTag (smGaugeAF ⟨9, by decide⟩) t) +
  GaussInt.scaleInt (c ⟨10, by decide⟩) (evalRepTag (smGaugeAF ⟨10, by decide⟩) t) +
  GaussInt.scaleInt (c ⟨11, by decide⟩) (evalRepTag (smGaugeAF ⟨11, by decide⟩) t)

private theorem smGauge_tag_eval :
    (∀ k : Fin 12, evalRepTag (smGaugeAF k) .zero = 0)
    ∧ ((List.finRange 12).map (fun k => evalRepTag (smGaugeAF k) .lam) = [⟨0, 3⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    ∧ ((List.finRange 12).map (fun k => evalRepTag (smGaugeAF k) .lamConj) = [⟨0, -3⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    ∧ ((List.finRange 12).map (fun k => evalRepTag (smGaugeAF k) .q00) = [0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, 0, 0, 0, 0])
    ∧ ((List.finRange 12).map (fun k => evalRepTag (smGaugeAF k) .q01) = [0, ⟨0, 1⟩, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    ∧ ((List.finRange 12).map (fun k => evalRepTag (smGaugeAF k) .q10) = [0, ⟨0, 1⟩, ⟨-1, 0⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    ∧ ((List.finRange 12).map (fun k => evalRepTag (smGaugeAF k) .q11) = [0, 0, 0, ⟨0, -1⟩, 0, 0, 0, 0, 0, 0, 0, 0])
    ∧ ((List.finRange 12).map (fun k => evalRepTag (smGaugeAF k) (.m 0 0)) = [⟨0, -1⟩, 0, 0, 0, 0, 0, ⟨0, 1⟩, 0, 0, 0, 0, ⟨0, 1⟩])
    ∧ ((List.finRange 12).map (fun k => evalRepTag (smGaugeAF k) (.m 0 1)) = [0, 0, 0, 0, ⟨0, 1⟩, ⟨1, 0⟩, 0, 0, 0, 0, 0, 0])
    ∧ ((List.finRange 12).map (fun k => evalRepTag (smGaugeAF k) (.m 0 2)) = [0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, ⟨1, 0⟩, 0, 0, 0])
    ∧ ((List.finRange 12).map (fun k => evalRepTag (smGaugeAF k) (.m 1 0)) = [0, 0, 0, 0, ⟨0, 1⟩, ⟨-1, 0⟩, 0, 0, 0, 0, 0, 0])
    ∧ ((List.finRange 12).map (fun k => evalRepTag (smGaugeAF k) (.m 1 1)) = [⟨0, -1⟩, 0, 0, 0, 0, 0, ⟨0, -1⟩, 0, 0, 0, 0, ⟨0, 1⟩])
    ∧ ((List.finRange 12).map (fun k => evalRepTag (smGaugeAF k) (.m 1 2)) = [0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, ⟨1, 0⟩, 0])
    ∧ ((List.finRange 12).map (fun k => evalRepTag (smGaugeAF k) (.m 2 0)) = [0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, ⟨-1, 0⟩, 0, 0, 0])
    ∧ ((List.finRange 12).map (fun k => evalRepTag (smGaugeAF k) (.m 2 1)) = [0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, 1⟩, ⟨-1, 0⟩, 0])
    ∧ ((List.finRange 12).map (fun k => evalRepTag (smGaugeAF k) (.m 2 2)) = [⟨0, -1⟩, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ⟨0, -2⟩]) := by
  decide

private theorem sumRepTag12_eval (c : Fin 12 → Int) (t : RepTag)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : GaussInt)
    (hv : (List.finRange 12).map (fun k => evalRepTag (smGaugeAF k) t) =
          [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]) :
    sumRepTag12 c t =
      GaussInt.scaleInt (c ⟨0, by decide⟩) v0 +
      GaussInt.scaleInt (c ⟨1, by decide⟩) v1 +
      GaussInt.scaleInt (c ⟨2, by decide⟩) v2 +
      GaussInt.scaleInt (c ⟨3, by decide⟩) v3 +
      GaussInt.scaleInt (c ⟨4, by decide⟩) v4 +
      GaussInt.scaleInt (c ⟨5, by decide⟩) v5 +
      GaussInt.scaleInt (c ⟨6, by decide⟩) v6 +
      GaussInt.scaleInt (c ⟨7, by decide⟩) v7 +
      GaussInt.scaleInt (c ⟨8, by decide⟩) v8 +
      GaussInt.scaleInt (c ⟨9, by decide⟩) v9 +
      GaussInt.scaleInt (c ⟨10, by decide⟩) v10 +
      GaussInt.scaleInt (c ⟨11, by decide⟩) v11 := by
  rw [finRange12_eq] at hv
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hv
  rcases hv with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩
  unfold sumRepTag12
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]

private theorem evalRepTag_scale6_eq_smGaugeSum (a : AFElem) (ha : IsSkewUnimodularAF a) (t : RepTag) :
    GaussInt.scaleInt 6 (evalRepTag a t) = sumRepTag12 (smGaugeCoeffs a) t := by
  rcases ha with ⟨hlam_re, ⟨q1, q2, q3, hq⟩, hm_skew, hunim⟩
  have hdiag_re : ∀ r : Fin 3, (a.m r r).re = 0 := by
    intro r
    have h := congrArg GaussInt.re (hm_skew r r)
    simp only [GaussInt.conj_re, GaussInt.neg] at h
    omega
  have hm_skew_re : ∀ r c : Fin 3, (a.m c r).re = -(a.m r c).re := by
    intro r c
    have h := congrArg GaussInt.re (hm_skew r c)
    simp only [GaussInt.conj_re, GaussInt.neg] at h
    exact h
  have hm_skew_im : ∀ r c : Fin 3, (a.m c r).im = (a.m r c).im := by
    intro r c
    have h := congrArg GaussInt.im (hm_skew r c)
    simp only [GaussInt.conj_im, GaussInt.neg] at h
    omega
  have te := smGauge_tag_eval
  cases t with
  | zero =>
    unfold evalRepTag sumRepTag12
    simp only [te.1]
    ext <;> simp [GaussInt.scaleInt]
  | lam =>
    rw [sumRepTag12_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ te.2.1]
    unfold evalRepTag smGaugeCoeffs
    ext <;> simp [GaussInt.scaleInt] <;> omega
  | lamConj =>
    rw [sumRepTag12_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ te.2.2.1]
    unfold evalRepTag smGaugeCoeffs
    ext <;> simp [GaussInt.scaleInt, GaussInt.conj] <;> omega
  | q00 =>
    rw [sumRepTag12_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ te.2.2.2.1]
    unfold evalRepTag smGaugeCoeffs
    rw [hq]
    ext <;> simp [Mat2.ofQuat, GaussInt.scaleInt] <;> omega
  | q01 =>
    rw [sumRepTag12_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ te.2.2.2.2.1]
    unfold evalRepTag smGaugeCoeffs
    rw [hq]
    ext <;> simp [Mat2.ofQuat, GaussInt.scaleInt] <;> omega
  | q10 =>
    rw [sumRepTag12_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ te.2.2.2.2.2.1]
    unfold evalRepTag smGaugeCoeffs
    rw [hq]
    ext <;> simp [Mat2.ofQuat, GaussInt.scaleInt, GaussInt.conj, GaussInt.neg] <;> omega
  | q11 =>
    rw [sumRepTag12_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ te.2.2.2.2.2.2.1]
    unfold evalRepTag smGaugeCoeffs
    rw [hq]
    ext <;> simp [Mat2.ofQuat, GaussInt.scaleInt, GaussInt.conj] <;> omega
  | m r c =>
    have h00 := hdiag_re 0; have h11 := hdiag_re 1; have h22 := hdiag_re 2
    have h10r := hm_skew_re 0 1; have h10i := hm_skew_im 0 1
    have h20r := hm_skew_re 0 2; have h20i := hm_skew_im 0 2
    have h21r := hm_skew_re 1 2; have h21i := hm_skew_im 1 2
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hfin3 r with rfl | rfl | rfl <;> rcases hfin3 c with rfl | rfl | rfl
    · rw [sumRepTag12_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ te.2.2.2.2.2.2.2.1]
      unfold evalRepTag smGaugeCoeffs; ext <;> simp [GaussInt.scaleInt] <;> omega
    · rw [sumRepTag12_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ te.2.2.2.2.2.2.2.2.1]
      unfold evalRepTag smGaugeCoeffs; ext <;> simp [GaussInt.scaleInt] <;> omega
    · rw [sumRepTag12_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ te.2.2.2.2.2.2.2.2.2.1]
      unfold evalRepTag smGaugeCoeffs; ext <;> simp [GaussInt.scaleInt] <;> omega
    · rw [sumRepTag12_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ te.2.2.2.2.2.2.2.2.2.2.1]
      unfold evalRepTag smGaugeCoeffs; ext <;> simp [GaussInt.scaleInt] <;> omega
    · rw [sumRepTag12_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ te.2.2.2.2.2.2.2.2.2.2.2.1]
      unfold evalRepTag smGaugeCoeffs; ext <;> simp [GaussInt.scaleInt] <;> omega
    · rw [sumRepTag12_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ te.2.2.2.2.2.2.2.2.2.2.2.2.1]
      unfold evalRepTag smGaugeCoeffs; ext <;> simp [GaussInt.scaleInt] <;> omega
    · rw [sumRepTag12_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ te.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      unfold evalRepTag smGaugeCoeffs; ext <;> simp [GaussInt.scaleInt] <;> omega
    · rw [sumRepTag12_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ te.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      unfold evalRepTag smGaugeCoeffs; ext <;> simp [GaussInt.scaleInt] <;> omega
    · rw [sumRepTag12_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ te.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
      unfold evalRepTag smGaugeCoeffs; ext <;> simp [GaussInt.scaleInt] <;> omega

/-- **EXACT UPPER RANK BOUND (`rank <= 12`, COMBINED WITH LINEAR INDEPENDENCE -> EXACT RANK `= 12`)**:
    For EVERY skew-Hermitian unimodular element `a in u(A_F)`, the scaled 32x32 inner
    gauge fluctuation `6 * (A - A^o)` lies EXACTLY in the integer span of the 12 SM gauge
    bosons `smGaugeMat 0..11` (zero extra bosons, zero missing bosons)! -/
theorem sm_12_bosons_span_all_skew_unimodular (a : AFElem) (ha : IsSkewUnimodularAF a) :
    ∃ c : Fin 12 → Int, Mat32.matEq (Mat32.scaleInt 6 (Mat32.gaugeFluct a.rep32)) (smGaugeLinComb c) := by
  refine ⟨smGaugeCoeffs a, fun i j => ?_⟩
  have h1 := evalRepTag_scale6_eq_smGaugeSum a ha (rep32Tag i j)
  have h2 := evalRepTag_scale6_eq_smGaugeSum a ha (rep32Tag (Mat32.swapIdx j) (Mat32.swapIdx i))
  unfold Mat32.scaleInt Mat32.gaugeFluct Mat32.sub Mat32.oppAction AFElem.rep32 smGaugeLinComb smGaugeMat
  unfold Mat32.gaugeFluct Mat32.sub Mat32.oppAction AFElem.rep32
  have h1r := congrArg GaussInt.re h1; have h1i := congrArg GaussInt.im h1
  have h2r := congrArg GaussInt.re h2; have h2i := congrArg GaussInt.im h2
  unfold sumRepTag12 at h1r h1i h2r h2i
  ext <;>
    simp only [GaussInt.scaleInt_re, GaussInt.scaleInt_im, GaussInt.sub_re, GaussInt.sub_im,
               GaussInt.add_re, GaussInt.add_im] at h1r h1i h2r h2i ⊢ <;>
    grind

/-- Right-singlet algebra element `a_R = (a_lam, 0, 0) in C subset A_F`. -/
def rightSingletAF (a_lam : GaussInt) : AFElem := ⟨a_lam, Mat2.zero, Mat3.zero⟩

/-- General Hermitian right-projected Higgs inner fluctuation `a_R [D_F, b] + h.c.`
    for ANY `a_lam in Z[i]` and ANY `b in A_F` (`b.q = Mat2.ofQuat alpha beta`). -/
def higgsFluctHalf (yn ye yu yd : Int) (a_lam : GaussInt) (b : AFElem) : Mat32 :=
  Mat32.mul (rightSingletAF a_lam).rep32 (Mat32.comm (diracDF yn ye yu yd) b.rep32)

def higgsFluct (yn ye yu yd : Int) (a_lam : GaussInt) (b : AFElem) : Mat32 :=
  let X := higgsFluctHalf yn ye yu yd a_lam b
  Mat32.add X (Mat32.dag X)

private theorem higgsMode_eq_higgsFluct (yn ye yu yd : Int) (k : Fin 4) :
    higgsMode yn ye yu yd k = higgsFluct yn ye yu yd 1 (higgsQuatAF k) := rfl

private theorem tag_rightSinglet_offdiag :
    ∀ i k : Fin 32, i ≠ k → (rep32Tag i k = .lam ∨ rep32Tag i k = .lamConj) → False := by
  decide

private theorem tag_rightSinglet_support (i : Fin 32) :
    (i.val = 0 ∨ (4 ≤ i.val ∧ i.val < 7) ∨ (16 ≤ i.val ∧ i.val < 20))
      → rep32Tag i i = .lam := by
  revert i; decide

private theorem tag_rightSinglet_conj_support (i : Fin 32) :
    (i.val = 1 ∨ (7 ≤ i.val ∧ i.val < 10)) → rep32Tag i i = .lamConj := by
  revert i; decide

private theorem tag_rightSinglet_other_zero (i : Fin 32) :
    ¬ (i.val = 0 ∨ i.val = 1 ∨ (4 ≤ i.val ∧ i.val < 10) ∨ (16 ≤ i.val ∧ i.val < 20)) →
      rep32Tag i i ≠ .lam ∧ rep32Tag i i ≠ .lamConj := by
  revert i; decide

private theorem tag_df_unique_partner :
    ∀ i r : Fin 32, r ≠ dfPartner i → dfTag i r = .zero := by
  decide

private theorem tag_hpR_rep_diag :
    ∀ i r : Fin 32, (i.val = 0 ∨ i.val = 1 ∨ (4 ≤ i.val ∧ i.val < 10) ∨ (16 ≤ i.val ∧ i.val < 20)) →
      r ≠ i → rep32Tag i r = .zero := by
  decide

private theorem dfPartner_antiLep :
    ∀ i : Fin 32, 16 ≤ i.val → i.val < 20 →
      16 ≤ (dfPartner i).val ∧ (dfPartner i).val < 20 := by
  decide

private theorem tag_hpR_partner_q :
    ∀ i j : Fin 32, (i.val = 0 ∨ (4 ≤ i.val ∧ i.val < 7)) →
      (rep32Tag (dfPartner i) j = .q00 → j = dfPartner i)
      ∧ (rep32Tag (dfPartner i) j = .q01 → j ≠ dfPartner i)
      ∧ (rep32Tag (dfPartner i) j = .zero ∨ rep32Tag (dfPartner i) j = .q00 ∨ rep32Tag (dfPartner i) j = .q01)
      ∧ (j = dfPartner i → rep32Tag (dfPartner i) j = .q00) := by
  decide

private theorem tag_hpR_conj_partner_q :
    ∀ i j : Fin 32, (i.val = 1 ∨ (7 ≤ i.val ∧ i.val < 10)) →
      (rep32Tag (dfPartner i) j = .q11 → j = dfPartner i)
      ∧ (rep32Tag (dfPartner i) j = .q10 → j ≠ dfPartner i)
      ∧ (rep32Tag (dfPartner i) j = .zero ∨ rep32Tag (dfPartner i) j = .q10 ∨ rep32Tag (dfPartner i) j = .q11)
      ∧ (j = dfPartner i → rep32Tag (dfPartner i) j = .q11) := by
  decide

private theorem evalDFTag_is_real (yn ye yu yd : Int) (t : DFTag) :
    (evalDFTag yn ye yu yd t).im = 0 := by
  cases t <;> rfl

private theorem rightSinglet_rep_offdiag (a_lam : GaussInt) (i k : Fin 32) (hne : i ≠ k) :
    (rightSingletAF a_lam).rep32 i k = 0 := by
  unfold rightSingletAF AFElem.rep32
  cases h : rep32Tag i k with
  | zero => rfl
  | lam => exact absurd (Or.inl h) (tag_rightSinglet_offdiag i k hne)
  | lamConj => exact absurd (Or.inr h) (tag_rightSinglet_offdiag i k hne)
  | q00 | q01 | q10 | q11 | m _ _ => rfl

private theorem higgsFluctHalf_eq_linComb (yn ye yu yd : Int) (a_lam alpha beta : GaussInt) (b : AFElem)
    (hbq : b.q = Mat2.ofQuat alpha beta) :
    let z0 := a_lam * (alpha - b.lam)
    let z1 := a_lam * beta
    let c : Fin 4 → Int := fun k => match k.val with | 0 => z0.re | 1 => z0.im | 2 => z1.re | _ => z1.im
    ∀ i j : Fin 32,
      higgsFluctHalf yn ye yu yd a_lam b i j =
        GaussInt.scaleInt (c ⟨0, by decide⟩) (higgsFluctHalf yn ye yu yd 1 (higgsQuatAF ⟨0, by decide⟩) i j) +
        GaussInt.scaleInt (c ⟨1, by decide⟩) (higgsFluctHalf yn ye yu yd 1 (higgsQuatAF ⟨1, by decide⟩) i j) +
        GaussInt.scaleInt (c ⟨2, by decide⟩) (higgsFluctHalf yn ye yu yd 1 (higgsQuatAF ⟨2, by decide⟩) i j) +
        GaussInt.scaleInt (c ⟨3, by decide⟩) (higgsFluctHalf yn ye yu yd 1 (higgsQuatAF ⟨3, by decide⟩) i j) := by
  intro z0 z1 c i j
  have hmul : ∀ (al : GaussInt) (bb : AFElem),
      higgsFluctHalf yn ye yu yd al bb i j =
        (rightSingletAF al).rep32 i i * Mat32.comm (diracDF yn ye yu yd) bb.rep32 i j := by
    intro al bb
    unfold higgsFluctHalf Mat32.mul
    exact Mat32.sumFin32_single _ i (fun r hr => by rw [rightSinglet_rep_offdiag al i r (fun heq => hr heq.symm), GaussInt.zero_mul])
  rw [hmul a_lam b, hmul 1 (higgsQuatAF ⟨0, by decide⟩), hmul 1 (higgsQuatAF ⟨1, by decide⟩),
      hmul 1 (higgsQuatAF ⟨2, by decide⟩), hmul 1 (higgsQuatAF ⟨3, by decide⟩)]
  by_cases hiA : i.val = 0 ∨ (4 ≤ i.val ∧ i.val < 7)
  · have htag_i : rep32Tag i i = .lam :=
      tag_rightSinglet_support i (by rcases hiA with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
    have hcomm : ∀ (bb : AFElem),
        Mat32.comm (diracDF yn ye yu yd) bb.rep32 i j =
          diracDF yn ye yu yd i (dfPartner i) * bb.rep32 (dfPartner i) j - bb.rep32 i i * diracDF yn ye yu yd i j := by
      intro bb
      unfold Mat32.comm Mat32.sub Mat32.mul
      have hL : Mat32.sumFin32 (fun r => diracDF yn ye yu yd i r * bb.rep32 r j) =
          diracDF yn ye yu yd i (dfPartner i) * bb.rep32 (dfPartner i) j :=
        Mat32.sumFin32_single _ (dfPartner i) (fun r hr => by unfold diracDF; rw [tag_df_unique_partner i r hr]; simp [evalDFTag, GaussInt.zero_mul])
      have hR : Mat32.sumFin32 (fun r => bb.rep32 i r * diracDF yn ye yu yd r j) =
          bb.rep32 i i * diracDF yn ye yu yd i j :=
        Mat32.sumFin32_single _ i (fun r hr => by
          unfold AFElem.rep32
          rw [tag_hpR_rep_diag i r (by rcases hiA with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))) hr]
          simp [evalRepTag, GaussInt.zero_mul])
      rw [hL, hR]
    rw [hcomm b, hcomm (higgsQuatAF ⟨0, by decide⟩), hcomm (higgsQuatAF ⟨1, by decide⟩),
        hcomm (higgsQuatAF ⟨2, by decide⟩), hcomm (higgsQuatAF ⟨3, by decide⟩)]
    have hp := tag_hpR_partner_q i j hiA
    have hDFim : (diracDF yn ye yu yd i (dfPartner i)).im = 0 := evalDFTag_is_real yn ye yu yd _
    rcases hp.2.2.1 with h0 | h00 | h01
    · have hjne : j ≠ dfPartner i := fun heq => by have := hp.2.2.2 heq; rw [h0] at this; cases this
      have hdfj : diracDF yn ye yu yd i j = 0 := by unfold diracDF; rw [tag_df_unique_partner i j hjne]; rfl
      simp only [AFElem.rep32, h0, evalRepTag, hdfj, GaussInt.mul_zero, GaussInt.sub_self, GaussInt.scaleInt]
      ext <;> simp
    · have hjeq : j = dfPartner i := hp.1 h00
      subst hjeq
      unfold rightSingletAF AFElem.rep32
      simp only [htag_i, h00, evalRepTag, hbq, higgsQuatAF, Mat2.ofQuat, z0, c]
      ext <;> simp [GaussInt.scaleInt, GaussInt.I, hDFim] <;> grind
    · have hjne : j ≠ dfPartner i := hp.2.1 h01
      have hdfj : diracDF yn ye yu yd i j = 0 := by unfold diracDF; rw [tag_df_unique_partner i j hjne]; rfl
      unfold rightSingletAF AFElem.rep32
      simp only [htag_i, h01, evalRepTag, hbq, higgsQuatAF, Mat2.ofQuat, hdfj, z1, c]
      ext <;> simp [GaussInt.scaleInt, GaussInt.I, hDFim] <;> grind
  · by_cases hiB : i.val = 1 ∨ (7 ≤ i.val ∧ i.val < 10)
    · have htag_i : rep32Tag i i = .lamConj := tag_rightSinglet_conj_support i hiB
      have hcomm : ∀ (bb : AFElem),
          Mat32.comm (diracDF yn ye yu yd) bb.rep32 i j =
            diracDF yn ye yu yd i (dfPartner i) * bb.rep32 (dfPartner i) j - bb.rep32 i i * diracDF yn ye yu yd i j := by
        intro bb
        unfold Mat32.comm Mat32.sub Mat32.mul
        have hL : Mat32.sumFin32 (fun r => diracDF yn ye yu yd i r * bb.rep32 r j) =
            diracDF yn ye yu yd i (dfPartner i) * bb.rep32 (dfPartner i) j :=
          Mat32.sumFin32_single _ (dfPartner i) (fun r hr => by unfold diracDF; rw [tag_df_unique_partner i r hr]; simp [evalDFTag, GaussInt.zero_mul])
        have hR : Mat32.sumFin32 (fun r => bb.rep32 i r * diracDF yn ye yu yd r j) =
            bb.rep32 i i * diracDF yn ye yu yd i j :=
          Mat32.sumFin32_single _ i (fun r hr => by
            unfold AFElem.rep32
            rw [tag_hpR_rep_diag i r (by rcases hiB with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl ⟨by omega, h.2⟩))) hr]
            simp [evalRepTag, GaussInt.zero_mul])
        rw [hL, hR]
      rw [hcomm b, hcomm (higgsQuatAF ⟨0, by decide⟩), hcomm (higgsQuatAF ⟨1, by decide⟩),
          hcomm (higgsQuatAF ⟨2, by decide⟩), hcomm (higgsQuatAF ⟨3, by decide⟩)]
      have hp := tag_hpR_conj_partner_q i j hiB
      have hDFim : (diracDF yn ye yu yd i (dfPartner i)).im = 0 := evalDFTag_is_real yn ye yu yd _
      rcases hp.2.2.1 with h0 | h10 | h11
      · have hjne : j ≠ dfPartner i := fun heq => by have := hp.2.2.2 heq; rw [h0] at this; cases this
        have hdfj : diracDF yn ye yu yd i j = 0 := by unfold diracDF; rw [tag_df_unique_partner i j hjne]; rfl
        simp only [AFElem.rep32, h0, evalRepTag, hdfj, GaussInt.mul_zero, GaussInt.sub_self, GaussInt.scaleInt]
        ext <;> simp
      · have hjne : j ≠ dfPartner i := hp.2.1 h10
        have hdfj : diracDF yn ye yu yd i j = 0 := by unfold diracDF; rw [tag_df_unique_partner i j hjne]; rfl
        unfold rightSingletAF AFElem.rep32
        simp only [htag_i, h10, evalRepTag, hbq, higgsQuatAF, Mat2.ofQuat, hdfj, z1, c]
        ext <;> simp [GaussInt.scaleInt, GaussInt.I, GaussInt.conj, GaussInt.neg, hDFim] <;> grind
      · have hjeq : j = dfPartner i := hp.1 h11
        subst hjeq
        unfold rightSingletAF AFElem.rep32
        simp only [htag_i, h11, evalRepTag, hbq, higgsQuatAF, Mat2.ofQuat, z0, c]
        ext <;> simp [GaussInt.scaleInt, GaussInt.I, GaussInt.conj, hDFim] <;> grind
    · by_cases hiC : 16 ≤ i.val ∧ i.val < 20
      · have hcomm0 : ∀ (bb : AFElem), Mat32.comm (diracDF yn ye yu yd) bb.rep32 i j = 0 := by
          intro bb
          unfold Mat32.comm Mat32.sub Mat32.mul
          have hL : Mat32.sumFin32 (fun r => diracDF yn ye yu yd i r * bb.rep32 r j) =
              diracDF yn ye yu yd i (dfPartner i) * bb.rep32 (dfPartner i) j :=
            Mat32.sumFin32_single _ (dfPartner i) (fun r hr => by unfold diracDF; rw [tag_df_unique_partner i r hr]; simp [evalDFTag, GaussInt.zero_mul])
          have hR : Mat32.sumFin32 (fun r => bb.rep32 i r * diracDF yn ye yu yd r j) =
              bb.rep32 i i * diracDF yn ye yu yd i j :=
            Mat32.sumFin32_single _ i (fun r hr => by
              unfold AFElem.rep32
              rw [tag_hpR_rep_diag i r (Or.inr (Or.inr (Or.inr hiC))) hr]
              simp [evalRepTag, GaussInt.zero_mul])
          rw [hL, hR]
          have hdp_in := dfPartner_antiLep i hiC.1 hiC.2
          by_cases hjeq : j = dfPartner i
          · subst hjeq
            have htag_dp : rep32Tag (dfPartner i) (dfPartner i) = .lam :=
              tag_rightSinglet_support (dfPartner i) (Or.inr (Or.inr hdp_in))
            have htag_ii : rep32Tag i i = .lam :=
              tag_rightSinglet_support i (Or.inr (Or.inr hiC))
            unfold AFElem.rep32
            rw [htag_dp, htag_ii]
            simp only [evalRepTag]
            ext <;> simp <;> grind
          · have hdfj : diracDF yn ye yu yd i j = 0 := by unfold diracDF; rw [tag_df_unique_partner i j hjeq]; rfl
            have hbrep : bb.rep32 (dfPartner i) j = 0 := by
              unfold AFElem.rep32
              rw [tag_hpR_rep_diag (dfPartner i) j (Or.inr (Or.inr (Or.inr hdp_in))) hjeq]
              rfl
            rw [hdfj, hbrep]; ext <;> simp
        rw [hcomm0 b, hcomm0 (higgsQuatAF ⟨0, by decide⟩), hcomm0 (higgsQuatAF ⟨1, by decide⟩),
            hcomm0 (higgsQuatAF ⟨2, by decide⟩), hcomm0 (higgsQuatAF ⟨3, by decide⟩)]
        ext <;> simp [GaussInt.scaleInt]
      · have hzeroR : ∀ (al : GaussInt), (rightSingletAF al).rep32 i i = 0 := by
          intro al
          have hno : ¬ (i.val = 0 ∨ i.val = 1 ∨ (4 ≤ i.val ∧ i.val < 10) ∨ (16 ≤ i.val ∧ i.val < 20)) := by omega
          have htags := tag_rightSinglet_other_zero i hno
          unfold rightSingletAF AFElem.rep32
          cases h : rep32Tag i i with
          | zero => rfl
          | lam => exact absurd h htags.1
          | lamConj => exact absurd h htags.2
          | q00 | q01 | q10 | q11 | m _ _ => rfl
        rw [hzeroR a_lam, hzeroR 1]
        ext <;> simp [GaussInt.scaleInt]

/-- **EXACT UPPER RANK BOUND (`rank <= 4`, COMBINED WITH `higgs_doublet_exact_rank_4` -> EXACT RANK `= 4`)**:
    For EVERY Yukawa tuple `(yn, ye, yu, yd)`, EVERY right-singlet coefficient `a_lam in Z[i]`,
    and EVERY `b in A_F` (`b.q = Mat2.ofQuat alpha beta`), the Hermitian Higgs inner fluctuation
    `a_R [D_F, b] + h.c.` equals `higgsLinComb yn ye yu yd c` identically across all 32x32 entries! -/
theorem higgs_doublet_span_exact_4 (yn ye yu yd : Int) (a_lam alpha beta : GaussInt) (b : AFElem)
    (hbq : b.q = Mat2.ofQuat alpha beta) :
    ∃ c : Fin 4 → Int, Mat32.matEq (higgsFluct yn ye yu yd a_lam b) (higgsLinComb yn ye yu yd c) := by
  let z0 := a_lam * (alpha - b.lam)
  let z1 := a_lam * beta
  let c : Fin 4 → Int := fun k => match k.val with | 0 => z0.re | 1 => z0.im | 2 => z1.re | _ => z1.im
  refine ⟨c, fun i j => ?_⟩
  have h1 := higgsFluctHalf_eq_linComb yn ye yu yd a_lam alpha beta b hbq i j
  have h2 := higgsFluctHalf_eq_linComb yn ye yu yd a_lam alpha beta b hbq j i
  unfold higgsLinComb
  rw [higgsMode_eq_higgsFluct, higgsMode_eq_higgsFluct, higgsMode_eq_higgsFluct, higgsMode_eq_higgsFluct]
  unfold higgsFluct Mat32.add Mat32.dag
  rw [h1, h2]
  ext <;> simp only [c, z0, z1, GaussInt.conj_re, GaussInt.conj_im, GaussInt.add_re, GaussInt.add_im,
                     GaussInt.scaleInt_re, GaussInt.scaleInt_im, GaussInt.mul_re, GaussInt.mul_im,
                     GaussInt.sub_re, GaussInt.sub_im] <;> grind

end E2_XIII_SMClosure
