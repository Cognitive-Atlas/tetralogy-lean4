/-
  E2_XIV_FlavorHopfUnification.ExactRings
  Exact Gaussian integers Z[i], exact Eisenstein integers Z[w] (w^2 + w + 1 = 0),
  and exact 3x3 matrix primitives over Z[i] and Z[w].
  Zero external dependencies, zero Mathlib, zero axioms, zero floating-point approximations.
-/

namespace E2_XIV_FlavorHopfUnification

/-- Exact Gaussian integer `re + im * i` in Z[i]. -/
@[ext]
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one  : GaussInt := ⟨1, 0⟩
def I    : GaussInt := ⟨0, 1⟩

def ofInt (n : Int) : GaussInt := ⟨n, 0⟩
def add (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GaussInt) : GaussInt := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GaussInt) : GaussInt := ⟨-a.re, -a.im⟩
def mul (a b : GaussInt) : GaussInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GaussInt) : GaussInt := ⟨a.re, -a.im⟩
def normSq (a : GaussInt) : Int := a.re * a.re + a.im * a.im

instance : Zero GaussInt := ⟨zero⟩
instance : One GaussInt := ⟨one⟩
instance : Add GaussInt := ⟨add⟩
instance : Sub GaussInt := ⟨sub⟩
instance : Neg GaussInt := ⟨neg⟩
instance : Mul GaussInt := ⟨mul⟩

@[simp] theorem zero_re : (0 : GaussInt).re = 0 := rfl
@[simp] theorem zero_im : (0 : GaussInt).im = 0 := rfl
@[simp] theorem one_re : (1 : GaussInt).re = 1 := rfl
@[simp] theorem one_im : (1 : GaussInt).im = 0 := rfl
@[simp] theorem add_re (a b : GaussInt) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : GaussInt) : (a + b).im = a.im + b.im := rfl
@[simp] theorem sub_re (a b : GaussInt) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : GaussInt) : (a - b).im = a.im - b.im := rfl
@[simp] theorem neg_re (a : GaussInt) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : GaussInt) : (-a).im = -a.im := rfl
@[simp] theorem mul_re (a b : GaussInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : GaussInt) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem conj_re (a : GaussInt) : a.conj.re = a.re := rfl
@[simp] theorem conj_im (a : GaussInt) : a.conj.im = -a.im := rfl

theorem mul_conj_im (a : GaussInt) : (a * a.conj).im = 0 := by
  simp only [mul_im, conj_re, conj_im]
  have h : a.re * -a.im = -(a.im * a.re) := by rw [Int.mul_neg, Int.mul_comm]
  omega

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have h3 : 0 ≤ (-a) * (-a) := Int.mul_nonneg h2 h2
    rw [Int.neg_mul_neg] at h3
    exact h3

theorem mul_conj_re_nonneg (a : GaussInt) : 0 ≤ (a * a.conj).re := by
  simp only [mul_re, conj_re, conj_im]
  have h1 : 0 ≤ a.re * a.re := int_sq_nonneg a.re
  have h2 : 0 ≤ a.im * a.im := int_sq_nonneg a.im
  have h3 : a.im * -a.im = -(a.im * a.im) := Int.mul_neg a.im a.im
  omega

theorem conj_add (a b : GaussInt) : (a + b).conj = a.conj + b.conj := by
  ext <;> simp <;> omega

theorem conj_sub (a b : GaussInt) : (a - b).conj = a.conj - b.conj := by
  ext <;> simp <;> omega

theorem conj_mul (a b : GaussInt) : (a * b).conj = a.conj * b.conj := by
  ext
  · simp only [conj_re, mul_re, conj_im, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  · simp only [conj_im, mul_im, conj_re, Int.mul_neg, Int.neg_mul]
    omega

theorem self_eq_conj_iff_im_zero (a : GaussInt) : a.conj = a ↔ a.im = 0 := by
  constructor
  · intro h
    have hi : -a.im = a.im := congrArg GaussInt.im h
    omega
  · intro h
    ext
    · rfl
    · simp only [conj_im]; omega

theorem mul_comm (a b : GaussInt) : a * b = b * a := by
  ext <;> simp [Int.mul_comm, Int.add_comm]

theorem mul_assoc (a b c : GaussInt) : a * b * c = a * (b * c) := by
  ext <;> simp only [mul_re, mul_im, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc] <;> omega

theorem add_comm (a b : GaussInt) : a + b = b + a := by
  ext <;> simp [Int.add_comm]

theorem add_assoc (a b c : GaussInt) : a + b + c = a + (b + c) := by
  ext <;> simp [Int.add_assoc]

theorem mul_add (a b c : GaussInt) : a * (b + c) = a * b + a * c := by
  ext <;> simp only [mul_re, mul_im, add_re, add_im, Int.mul_add] <;> omega

theorem add_mul (a b c : GaussInt) : (a + b) * c = a * c + b * c := by
  ext <;> simp only [mul_re, mul_im, add_re, add_im, Int.add_mul] <;> omega

theorem sub_mul (a b c : GaussInt) : (a - b) * c = a * c - b * c := by
  ext <;> simp only [mul_re, mul_im, sub_re, sub_im, Int.sub_mul] <;> omega

theorem mul_sub (a b c : GaussInt) : a * (b - c) = a * b - a * c := by
  ext <;> simp only [mul_re, mul_im, sub_re, sub_im, Int.mul_sub] <;> omega

end GaussInt

/-- Exact Eisenstein integer `a + b * w` in Z[w] where `w^2 + w + 1 = 0` (`w^3 = 1`). -/
@[ext]
structure EisensteinInt where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace EisensteinInt

def zero : EisensteinInt := ⟨0, 0⟩
def one  : EisensteinInt := ⟨1, 0⟩
def w    : EisensteinInt := ⟨0, 1⟩
def w2   : EisensteinInt := ⟨-1, -1⟩

def add (x y : EisensteinInt) : EisensteinInt := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : EisensteinInt) : EisensteinInt := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : EisensteinInt) : EisensteinInt := ⟨-x.a, -x.b⟩
/-- `(a + b w)(c + d w) = (ac - bd) + (ad + bc - bd) w` since `w^2 = -1 - w`. -/
def mul (x y : EisensteinInt) : EisensteinInt :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
/-- Complex conjugation `w* = w^2 = -1 - w`: `(a + b w)* = (a - b) - b w`. -/
def conj (x : EisensteinInt) : EisensteinInt := ⟨x.a - x.b, -x.b⟩

instance : Zero EisensteinInt := ⟨zero⟩
instance : One EisensteinInt := ⟨one⟩
instance : Add EisensteinInt := ⟨add⟩
instance : Sub EisensteinInt := ⟨sub⟩
instance : Neg EisensteinInt := ⟨neg⟩
instance : Mul EisensteinInt := ⟨mul⟩

@[simp] theorem zero_a : (0 : EisensteinInt).a = 0 := rfl
@[simp] theorem zero_b : (0 : EisensteinInt).b = 0 := rfl
@[simp] theorem one_a : (1 : EisensteinInt).a = 1 := rfl
@[simp] theorem one_b : (1 : EisensteinInt).b = 0 := rfl
@[simp] theorem add_a (x y : EisensteinInt) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : EisensteinInt) : (x + y).b = x.b + y.b := rfl
@[simp] theorem sub_a (x y : EisensteinInt) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : EisensteinInt) : (x - y).b = x.b - y.b := rfl
@[simp] theorem mul_a (x y : EisensteinInt) : (x * y).a = x.a * y.a - x.b * y.b := rfl
@[simp] theorem mul_b (x y : EisensteinInt) : (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl

/-- Exact cube-root-of-unity sum identity `1 + w + w^2 = 0`. -/
theorem cyclotomic_sum_zero : one + w + w2 = zero := by decide

/-- Exact `w * w = w^2` and `w^3 = 1`. -/
theorem w_sq_eq_w2 : w * w = w2 := by decide
theorem w_cube_eq_one : w * w * w = one := by decide

/-- `w^k` for `k mod 3`. -/
def powW (k : Int) : EisensteinInt :=
  match k % 3 with
  | 0 => one
  | 1 => w
  | _ => w2

theorem sum_powW_zero_of_ne_mod3 (q : Int) (hq : q % 3 ≠ 0) :
    powW (0 * q) + powW (1 * q) + powW (2 * q) = zero := by
  have hmod : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · have h0 : (0 * q) % 3 = 0 := by omega
    have h1' : (1 * q) % 3 = 1 := by omega
    have h2' : (2 * q) % 3 = 2 := by omega
    unfold powW; rw [h0, h1', h2']; decide
  · have h0 : (0 * q) % 3 = 0 := by omega
    have h1' : (1 * q) % 3 = 2 := by omega
    have h2' : (2 * q) % 3 = 1 := by omega
    unfold powW; rw [h0, h1', h2']; decide

theorem mul_zero (x : EisensteinInt) : x * 0 = 0 := by
  ext <;> simp

theorem zero_mul (x : EisensteinInt) : 0 * x = 0 := by
  ext <;> simp

theorem add_mul (x y z : EisensteinInt) : (x + y) * z = x * z + y * z := by
  ext <;> simp only [mul_a, mul_b, add_a, add_b, Int.add_mul] <;> omega

theorem mul_add (x y z : EisensteinInt) : x * (y + z) = x * y + x * z := by
  ext <;> simp only [mul_a, mul_b, add_a, add_b, Int.mul_add] <;> omega

theorem mul_one (x : EisensteinInt) : x * 1 = x := by
  ext <;> simp

end EisensteinInt

/-- Exact 3x3 matrix over Z[i]. -/
structure Mat3 where
  e00 : GaussInt
  e01 : GaussInt
  e02 : GaussInt
  e10 : GaussInt
  e11 : GaussInt
  e12 : GaussInt
  e20 : GaussInt
  e21 : GaussInt
  e22 : GaussInt
  deriving DecidableEq, Repr

namespace Mat3

def dag (M : Mat3) : Mat3 :=
  ⟨M.e00.conj, M.e10.conj, M.e20.conj,
   M.e01.conj, M.e11.conj, M.e21.conj,
   M.e02.conj, M.e12.conj, M.e22.conj⟩

def isHermitian (M : Mat3) : Prop := M.dag = M

def mul (A B : Mat3) : Mat3 :=
  ⟨ A.e00 * B.e00 + A.e01 * B.e10 + A.e02 * B.e20,
    A.e00 * B.e01 + A.e01 * B.e11 + A.e02 * B.e21,
    A.e00 * B.e02 + A.e01 * B.e12 + A.e02 * B.e22,
    A.e10 * B.e00 + A.e11 * B.e10 + A.e12 * B.e20,
    A.e10 * B.e01 + A.e11 * B.e11 + A.e12 * B.e21,
    A.e10 * B.e02 + A.e11 * B.e12 + A.e12 * B.e22,
    A.e20 * B.e00 + A.e21 * B.e10 + A.e22 * B.e20,
    A.e20 * B.e01 + A.e21 * B.e11 + A.e22 * B.e21,
    A.e20 * B.e02 + A.e21 * B.e12 + A.e22 * B.e22 ⟩

/-- Exact Leibniz determinant of a 3x3 matrix over Z[i]. -/
def det3 (M : Mat3) : GaussInt :=
  M.e00 * (M.e11 * M.e22 - M.e12 * M.e21)
  - M.e01 * (M.e10 * M.e22 - M.e12 * M.e20)
  + M.e02 * (M.e10 * M.e21 - M.e11 * M.e20)

end Mat3

/-- Exact 3x3 matrix over Eisenstein integers Z[w] (for Z_3 averaging around tau = w). -/
structure Mat3W where
  e00 : EisensteinInt
  e01 : EisensteinInt
  e02 : EisensteinInt
  e10 : EisensteinInt
  e11 : EisensteinInt
  e12 : EisensteinInt
  e20 : EisensteinInt
  e21 : EisensteinInt
  e22 : EisensteinInt
  deriving DecidableEq, Repr

namespace Mat3W

def dag (M : Mat3W) : Mat3W :=
  ⟨M.e00.conj, M.e10.conj, M.e20.conj,
   M.e01.conj, M.e11.conj, M.e21.conj,
   M.e02.conj, M.e12.conj, M.e22.conj⟩

def mul (A B : Mat3W) : Mat3W :=
  ⟨ A.e00 * B.e00 + A.e01 * B.e10 + A.e02 * B.e20,
    A.e00 * B.e01 + A.e01 * B.e11 + A.e02 * B.e21,
    A.e00 * B.e02 + A.e01 * B.e12 + A.e02 * B.e22,
    A.e10 * B.e00 + A.e11 * B.e10 + A.e12 * B.e20,
    A.e10 * B.e01 + A.e11 * B.e11 + A.e12 * B.e21,
    A.e10 * B.e02 + A.e11 * B.e12 + A.e12 * B.e22,
    A.e20 * B.e00 + A.e21 * B.e10 + A.e22 * B.e20,
    A.e20 * B.e01 + A.e21 * B.e11 + A.e22 * B.e21,
    A.e20 * B.e02 + A.e21 * B.e12 + A.e22 * B.e22 ⟩

def sub (A B : Mat3W) : Mat3W :=
  ⟨ A.e00 - B.e00, A.e01 - B.e01, A.e02 - B.e02,
    A.e10 - B.e10, A.e11 - B.e11, A.e12 - B.e12,
    A.e20 - B.e20, A.e21 - B.e21, A.e22 - B.e22 ⟩

def comm (A B : Mat3W) : Mat3W := sub (mul A B) (mul B A)

def zero : Mat3W := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

end Mat3W

end E2_XIV_FlavorHopfUnification
