/-
PeterWeylAndTorusFlux.lean — Exact 16-Weyl-fermion unimodular hypercharge
decomposition & chiral anomaly cancellation (Eq. 4.1) and exact 't Hooft
twisted magnetic plaquette quantization on an arbitrary N x N torus (E2-XII §4.1, §5.1-5.2).

Zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace E2_XII_UnifiedAtom

/-! ### 1. Exact 16-Weyl-Fermion Unimodular Hypercharge Decomposition (§4.1, Eq. 4.1) -/

/-- One SM generation of 16 Weyl fermions carrying `(chirality, 6 * Y_C, 6 * Y_M3)`:
    `chirality = +1` for left-handed (`8` states), `-1` for right-handed (`8` states),
    and `6 * Y = 6 * Y_C + 6 * Y_M3`:
    - `nu_L, e_L` (2, LH): `(+1, -3, 0)`
    - `nu_R` (1, RH): `(-1, 0, 0)`
    - `e_R` (1, RH): `(-1, -6, 0)`
    - `u_L, d_L` (6, LH): `(+1, 0, +1)`
    - `u_R` (3, RH): `(-1, +3, +1)` -> `6Y = +4`
    - `d_R` (3, RH): `(-1, -3, +1)` -> `6Y = -2` -/
structure WeylHypercharge where
  chi : Int
  yC6 : Int
  yM36 : Int

def sm16Hypercharges6 : List WeylHypercharge :=
  [ ⟨1, -3, 0⟩, ⟨1, -3, 0⟩, ⟨-1, 0, 0⟩, ⟨-1, -6, 0⟩,
    ⟨1, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 0, 1⟩, ⟨1, 0, 1⟩,
    ⟨-1, 3, 1⟩, ⟨-1, 3, 1⟩, ⟨-1, 3, 1⟩,
    ⟨-1, -3, 1⟩, ⟨-1, -3, 1⟩, ⟨-1, -3, 1⟩ ]

def sumList (l : List Int) : Int :=
  l.foldl (· + ·) 0

/-- **Exact Pure-SU(2) Peter-Weyl Unimodular Hypercharge & Anomaly Theorem (§4.1, Eq. 4.1)**:
    Over all 16 Weyl fermions of one generation (`Y = Y_C + Y_M3`, scaled by 6):
    1. Exactly 16 states (`8` LH, `8` RH);
    2. Chiral gravitational anomaly cancels: `sum chi * (6 Y) = 0`;
    3. Chiral cubic `U(1)_Y^3` anomaly cancels: `sum chi * (6 Y)^3 = 0`;
    4. Exact `C x M_3` cross-term cancellation between `u_R` and `d_R`: `sum Y_C * Y_M3 = 0`;
    5. Exact quadratic weights: `sum (6 Y_C)^2 = 108` (`9/3`), `sum (6 Y_M3)^2 = 12` (`1/3`),
       `sum (6 Y)^2 = 120` (`10/3`), giving the exact `(9/10, 1/10)` weights of Eq. (4.1)! -/
theorem pure_su2_peter_weyl_hypercharge_weights :
    sm16Hypercharges6.length = 16
    ∧ sumList (sm16Hypercharges6.map fun f => f.chi * (f.yC6 + f.yM36)) = 0
    ∧ sumList (sm16Hypercharges6.map fun f =>
        f.chi * (f.yC6 + f.yM36) * (f.yC6 + f.yM36) * (f.yC6 + f.yM36)) = 0
    ∧ sumList (sm16Hypercharges6.map fun f => f.yC6 * f.yM36) = 0
    ∧ sumList (sm16Hypercharges6.map fun f => f.yC6 * f.yC6) = 108
    ∧ sumList (sm16Hypercharges6.map fun f => f.yM36 * f.yM36) = 12
    ∧ sumList (sm16Hypercharges6.map fun f => (f.yC6 + f.yM36) * (f.yC6 + f.yM36)) = 120 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Exact Coupling Ordering Under Positive Peter-Weyl Diffusion `tau_q > 0` (Eq. 4.1)**:
    For any positive scale `C0 > 0` and weights satisfying `w1 < w12` and
    `10 * w12 < 9 * w0 + w1` (fulfilled by `e^{-2 tau_q} < e^{-3/4 tau_q} < 1`):
    `alpha_3^{-1} < alpha_2^{-1} < alpha_1^{-1}` (cleared by factor 10). -/
theorem peter_weyl_coupling_ordering (C0 w0 w12 w1 : Int)
    (hC0 : 0 < C0) (h12 : w1 < w12)
    (h_mid : 10 * w12 < 9 * w0 + w1) :
    10 * (C0 * w1) < 10 * (C0 * w12)
    ∧ 10 * (C0 * w12) < C0 * (9 * w0 + w1) := by
  constructor
  · have hstep : C0 * w1 < C0 * w12 := Int.mul_lt_mul_of_pos_left h12 hC0
    omega
  · have hstep : C0 * (10 * w12) < C0 * (9 * w0 + w1) := Int.mul_lt_mul_of_pos_left h_mid hC0
    have hl : 10 * (C0 * w12) = C0 * (10 * w12) := by
      rw [← Int.mul_assoc, Int.mul_comm 10 C0, Int.mul_assoc]
    rw [hl]
    exact hstep

/-! ### 2. Exact 't Hooft Magnetic Torus Plaquette Quantization (§5.1) -/

/-- Exact discrete 't Hooft link phases (in units of `2*pi / N^2`) on an
    `N x N` periodic magnetic torus with magnetic flux integer `M` (§5.1):
    - `U_x(ix, iy) = exp(i 2 pi A_x / N^2)` with `A_x(N-1, iy) = -M * N * iy`, `0` otherwise;
    - `U_y(ix, iy) = exp(i 2 pi A_y / N^2)` with `A_y(ix, iy) = M * ix`. -/
def thooftAx (N : Nat) (M : Int) (ix iy : Nat) : Int :=
  if ix + 1 = N then -(M * (N : Int) * (iy : Int)) else 0

def thooftAy (M : Int) (ix : Nat) : Int :=
  M * (ix : Int)

/-- Discrete plaquette phase `Phi_plaq(ix, iy)` (in units of `2*pi / N^2`)
    around the elementary square `(ix, iy) -> (ix+1, iy) -> (ix+1, iy+1) -> (ix, iy+1)`. -/
def thooftPlaquette (N : Nat) (M : Int) (ix iy : Nat) : Int :=
  thooftAx N M ix iy
  + thooftAy M ((ix + 1) % N)
  - thooftAx N M ix ((iy + 1) % N)
  - thooftAy M ix

/-- **Universal Lattice Magnetic-Torus Quantization Theorem (§5.1, Table 5.1)**:
    For EVERY lattice size `N >= 2`, EVERY integer flux `M : Int`, and EVERY
    plaquette `(ix, iy)` on the `N x N` torus (`ix < N, iy < N`), including
    the twisted boundary edges and the corner `(N - 1, N - 1)`:
    `Phi_plaq(ix, iy) == M (mod N^2)`!
    Specifically, `Phi_plaq = M` on all `N^2 - 1` non-corner plaquettes and
    `Phi_plaq = M - M * N^2` on the corner plaquette `(N - 1, N - 1)`. -/
theorem thooft_torus_exact_uniform_plaquette (N : Nat) (_hN : 2 ≤ N)
    (M : Int) (ix iy : Nat) (hix : ix < N) (hiy : iy < N) :
    (thooftPlaquette N M ix iy - M) % ((N : Int) * (N : Int)) = 0 := by
  unfold thooftPlaquette thooftAx thooftAy
  by_cases hx : ix + 1 = N
  · simp only [hx, ↓reduceIte, Nat.mod_self, Int.ofNat_zero]
    by_cases hy : iy + 1 = N
    · have hmody : (iy + 1) % N = 0 := by rw [hy]; exact Nat.mod_self N
      simp only [hmody, Int.ofNat_zero]
      have hixZ : (ix : Int) = (N : Int) - 1 := by omega
      have hiyZ : (iy : Int) = (N : Int) - 1 := by omega
      rw [hixZ, hiyZ]
      have hdiff : -(M * (N : Int) * ((N : Int) - 1)) + M * 0
          - -(M * (N : Int) * 0) - M * ((N : Int) - 1) - M
          = (-M) * ((N : Int) * (N : Int)) := by
        have h1 : M * (N : Int) * ((N : Int) - 1) = M * ((N : Int) * (N : Int)) - M * (N : Int) := by
          rw [Int.mul_sub, Int.mul_one, Int.mul_assoc]
        have h2 : M * ((N : Int) - 1) = M * (N : Int) - M := by
          rw [Int.mul_sub, Int.mul_one]
        have h0 : M * (0 : Int) = 0 := Int.mul_zero M
        have h0b : M * (N : Int) * (0 : Int) = 0 := Int.mul_zero (M * (N : Int))
        rw [h1, h2, h0, h0b, Int.neg_mul]
        omega
      rw [hdiff]
      exact Int.mul_emod_left (-M) ((N : Int) * (N : Int))
    · have hiy_lt : iy + 1 < N := by omega
      have hmody : (iy + 1) % N = iy + 1 := Nat.mod_eq_of_lt hiy_lt
      rw [hmody]
      have hixZ : (ix : Int) = (N : Int) - 1 := by omega
      have hiy1Z : ((iy + 1 : Nat) : Int) = (iy : Int) + 1 := by omega
      rw [hixZ, hiy1Z]
      have hzero : -(M * (N : Int) * (iy : Int)) + M * 0
          - -(M * (N : Int) * ((iy : Int) + 1)) - M * ((N : Int) - 1) - M = 0 := by
        have h1 : M * (N : Int) * ((iy : Int) + 1) = M * (N : Int) * (iy : Int) + M * (N : Int) := by
          rw [Int.mul_add, Int.mul_one]
        have h2 : M * ((N : Int) - 1) = M * (N : Int) - M := by
          rw [Int.mul_sub, Int.mul_one]
        have h0 : M * (0 : Int) = 0 := Int.mul_zero M
        rw [h1, h2, h0]
        omega
      rw [hzero]
      exact Int.zero_emod _
  · have hix_lt : ix + 1 < N := by omega
    have hmodx : (ix + 1) % N = ix + 1 := Nat.mod_eq_of_lt hix_lt
    simp only [hx, ↓reduceIte, hmodx]
    have hix1Z : ((ix + 1 : Nat) : Int) = (ix : Int) + 1 := by omega
    rw [hix1Z]
    have hzero : (0 : Int) + M * ((ix : Int) + 1) - 0 - M * (ix : Int) - M = 0 := by
      rw [Int.mul_add, Int.mul_one]
      omega
    rw [hzero]
    exact Int.zero_emod _

/-- **Trilinear Yukawa Flux & Wilson-Line Closure (§5.2)**:
    With `M_L = +3, M_R = +3` (three chiral generations), flux conservation
    `M_L + M_R + M_H = 0` uniquely fixes `M_H = -6`, and opposite Wilson shifts
    `zeta_L = +yw, zeta_R = -yw, zeta_H = 0` preserve exact gauge invariance. -/
theorem yukawa_torus_flux_and_shift_conservation (M_H yw : Int) :
    (3 + 3 + M_H = 0 ↔ M_H = -6)
    ∧ (yw + (-yw) + 0 = 0) := by
  omega

end E2_XII_UnifiedAtom
