/-!
# Commutative Rings, `R5 = ℤ[α]/(α² - 3α + 1)`, and Finite Sums/Products

Standalone pure Lean 4 algebraic foundation for the OEIS A400778 formalization.
-/

namespace A400778

/-- Minimal commutative ring with unity. -/
class CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  neg_add_cancel : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing

variable {R : Type} [CRing R]

def sub (a b : R) : R := CRing.add a (CRing.neg b)

def ofNat : Nat → R
  | 0 => CRing.zero
  | n + 1 => CRing.add (ofNat n) CRing.one

def ofInt : Int → R
  | Int.ofNat n => ofNat n
  | Int.negSucc n => CRing.neg (ofNat (n + 1))

def pow (a : R) : Nat → R
  | 0 => CRing.one
  | n + 1 => CRing.mul (pow a n) a

theorem add_zero (a : R) : CRing.add a CRing.zero = a := by
  rw [CRing.add_comm, CRing.zero_add]

theorem add_neg_cancel (a : R) : CRing.add a (CRing.neg a) = CRing.zero := by
  rw [CRing.add_comm, CRing.neg_add_cancel]

theorem mul_one (a : R) : CRing.mul a CRing.one = a := by
  rw [CRing.mul_comm, CRing.one_mul]

theorem right_distrib (a b c : R) :
    CRing.mul (CRing.add a b) c = CRing.add (CRing.mul a c) (CRing.mul b c) := by
  rw [CRing.mul_comm, CRing.left_distrib, CRing.mul_comm c a, CRing.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : CRing.add a b = CRing.add a c) : b = c := by
  have h1 : CRing.add (CRing.neg a) (CRing.add a b) = CRing.add (CRing.neg a) (CRing.add a c) :=
    congrArg (CRing.add (CRing.neg a)) h
  rw [← CRing.add_assoc, ← CRing.add_assoc, CRing.neg_add_cancel, CRing.zero_add, CRing.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : CRing.mul a CRing.zero = CRing.zero := by
  have h : CRing.add (CRing.mul a CRing.zero) (CRing.mul a CRing.zero) =
           CRing.add (CRing.mul a CRing.zero) CRing.zero := by
    rw [← CRing.left_distrib, CRing.add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : CRing.mul CRing.zero a = CRing.zero := by
  rw [CRing.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : CRing.add a b = CRing.zero) : CRing.neg a = b := by
  apply add_left_cancel (a := a)
  rw [add_neg_cancel, h]

theorem neg_zero : CRing.neg (CRing.zero : R) = CRing.zero :=
  neg_eq_of_add_eq_zero (CRing.zero_add _)

theorem neg_neg (a : R) : CRing.neg (CRing.neg a) = a :=
  neg_eq_of_add_eq_zero (CRing.neg_add_cancel a)

theorem neg_add (a b : R) : CRing.neg (CRing.add a b) = CRing.add (CRing.neg a) (CRing.neg b) := by
  apply neg_eq_of_add_eq_zero
  rw [CRing.add_assoc, ← CRing.add_assoc b, CRing.add_comm b (CRing.neg a),
      CRing.add_assoc (CRing.neg a), add_neg_cancel, add_zero, add_neg_cancel]

theorem mul_neg (a b : R) : CRing.mul a (CRing.neg b) = CRing.neg (CRing.mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← CRing.left_distrib, add_neg_cancel, mul_zero]

theorem neg_mul (a b : R) : CRing.mul (CRing.neg a) b = CRing.neg (CRing.mul a b) := by
  rw [CRing.mul_comm, mul_neg, CRing.mul_comm]

theorem neg_mul_neg (a b : R) : CRing.mul (CRing.neg a) (CRing.neg b) = CRing.mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem neg_one_mul (a : R) : CRing.mul (CRing.neg CRing.one) a = CRing.neg a := by
  rw [neg_mul, CRing.one_mul]

theorem sub_self (a : R) : sub a a = CRing.zero := add_neg_cancel a

theorem sub_zero (a : R) : sub a CRing.zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem zero_sub (a : R) : sub CRing.zero a = CRing.neg a := by
  unfold sub; rw [CRing.zero_add]

theorem neg_sub (a b : R) : CRing.neg (sub a b) = sub b a := by
  unfold sub; rw [neg_add, neg_neg, CRing.add_comm]

theorem sub_add_cancel (a b : R) : CRing.add (sub a b) b = a := by
  unfold sub; rw [CRing.add_assoc, CRing.neg_add_cancel, add_zero]

theorem add_sub_cancel (a b : R) : sub (CRing.add a b) b = a := by
  unfold sub; rw [CRing.add_assoc, add_neg_cancel, add_zero]

theorem mul_sub (a b c : R) :
    CRing.mul a (sub b c) = sub (CRing.mul a b) (CRing.mul a c) := by
  unfold sub; rw [CRing.left_distrib, mul_neg]

theorem sub_mul (a b c : R) :
    CRing.mul (sub a b) c = sub (CRing.mul a c) (CRing.mul b c) := by
  unfold sub; rw [right_distrib, neg_mul]

theorem pow_zero (a : R) : pow a 0 = CRing.one := rfl
theorem pow_succ (a : R) (n : Nat) : pow a (n + 1) = CRing.mul (pow a n) a := rfl
theorem pow_one (a : R) : pow a 1 = a := by simp [pow, CRing.one_mul]

theorem pow_add (a : R) (m n : Nat) : pow a (m + n) = CRing.mul (pow a m) (pow a n) := by
  induction n with
  | zero => simp [pow, mul_one]
  | succ k ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, CRing.mul_assoc]

theorem mul_pow (a b : R) (n : Nat) :
    pow (CRing.mul a b) n = CRing.mul (pow a n) (pow b n) := by
  induction n with
  | zero => simp [pow, CRing.one_mul]
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, CRing.mul_assoc,
        ← CRing.mul_assoc (pow b k) a b, CRing.mul_comm (pow b k) a,
        CRing.mul_assoc a (pow b k) b, ← CRing.mul_assoc]

theorem one_pow (n : Nat) : pow (CRing.one : R) n = CRing.one := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, CRing.one_mul]

theorem ofNat_add (m n : Nat) :
    ofNat (R := R) (m + n) = CRing.add (ofNat m) (ofNat n) := by
  induction n with
  | zero => simp [ofNat, add_zero]
  | succ k ih => rw [Nat.add_succ, ofNat, ofNat, ih, CRing.add_assoc]

theorem ofNat_mul (m n : Nat) :
    ofNat (R := R) (m * n) = CRing.mul (ofNat m) (ofNat n) := by
  induction n with
  | zero => simp [ofNat, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNat_add, ofNat, CRing.left_distrib, ih, mul_one]

theorem ofInt_add (a b : Int) :
    ofInt (R := R) (a + b) = CRing.add (ofInt a) (ofInt b) := by
  have sub_helper : ∀ m n : Nat,
      ofInt (R := R) (Int.subNatNat m n) = CRing.add (ofNat m) (CRing.neg (ofNat n)) := by
    intro m n
    unfold Int.subNatNat
    cases h : n - m with
    | zero =>
      have hm : m = (m - n) + n := by omega
      change ofNat (m - n) = CRing.add (ofNat m) (CRing.neg (ofNat n))
      have h1 : ofNat (R := R) m = CRing.add (ofNat (m - n)) (ofNat n) := by
        rw [← ofNat_add, ← hm]
      rw [h1, CRing.add_assoc, add_neg_cancel, add_zero]
    | succ d =>
      have hn : n = m + (d + 1) := by omega
      change CRing.neg (ofNat (d + 1)) = CRing.add (ofNat m) (CRing.neg (ofNat n))
      have h1 : ofNat (R := R) n = CRing.add (ofNat m) (ofNat (d + 1)) := by
        rw [← ofNat_add, ← hn]
      rw [h1, neg_add, ← CRing.add_assoc, add_neg_cancel, CRing.zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      show ofNat (m + n) = CRing.add (ofNat m) (ofNat n)
      exact ofNat_add m n
    | negSucc n =>
      exact sub_helper m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.add_comm, CRing.add_comm]
      exact sub_helper n (m + 1)
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [h]
      show CRing.neg (ofNat (m + n + 1 + 1)) =
        CRing.add (CRing.neg (ofNat (m + 1))) (CRing.neg (ofNat (n + 1)))
      have h2 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h2, ofNat_add, neg_add]

theorem ofInt_neg (a : Int) : ofInt (R := R) (-a) = CRing.neg (ofInt a) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← ofInt_add, Int.add_right_neg]
  rfl

theorem ofInt_mul (a b : Int) :
    ofInt (R := R) (a * b) = CRing.mul (ofInt a) (ofInt b) := by
  have hneg : ∀ k : Nat, Int.negSucc k = -(Int.ofNat (k + 1)) := fun _ => rfl
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      show ofNat (m * n) = CRing.mul (ofNat m) (ofNat n)
      exact ofNat_mul m n
    | negSucc n =>
      rw [hneg n, Int.mul_neg, ofInt_neg]
      show CRing.neg (ofNat (m * (n + 1))) = CRing.mul (ofNat m) (CRing.neg (ofNat (n + 1)))
      rw [mul_neg, ofNat_mul]
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [hneg m, Int.neg_mul, ofInt_neg]
      show CRing.neg (ofNat ((m + 1) * n)) = CRing.mul (CRing.neg (ofNat (m + 1))) (ofNat n)
      rw [neg_mul, ofNat_mul]
    | negSucc n =>
      rw [hneg m, hneg n, Int.neg_mul_neg]
      show ofNat ((m + 1) * (n + 1)) = CRing.mul (CRing.neg (ofNat (m + 1))) (CRing.neg (ofNat (n + 1)))
      rw [neg_mul_neg, ofNat_mul]

theorem ofInt_zero : ofInt (R := R) 0 = CRing.zero := rfl
theorem ofInt_one : ofInt (R := R) 1 = CRing.one := by
  show CRing.add CRing.zero CRing.one = CRing.one
  exact CRing.zero_add _

end CRing

/-- `Int` is a `CRing`. -/
instance : CRing Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add_cancel := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

theorem CRing.ofNat_int (n : Nat) : CRing.ofNat (R := Int) n = (n : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show CRing.ofNat (R := Int) k + 1 = ((k + 1 : Nat) : Int)
    rw [ih]; omega

theorem CRing.ofInt_int (a : Int) : CRing.ofInt (R := Int) a = a := by
  cases a with
  | ofNat n => exact CRing.ofNat_int n
  | negSucc n =>
    show -(CRing.ofNat (R := Int) (n + 1)) = Int.negSucc n
    rw [CRing.ofNat_int]; omega

theorem CRing.pow_int (a : Int) (n : Nat) : CRing.pow a n = a ^ n := by
  induction n with
  | zero => exact (Int.pow_zero a).symm
  | succ k ih =>
    show CRing.pow a k * a = a ^ (k + 1)
    rw [ih, Int.pow_succ]

/-- The quadratic ring `R5 = ℤ[α] / (α² - 3α + 1)` used to diagonalize `L_O(5, k)` without reals. -/
@[ext]
structure R5 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace R5

def zero : R5 := ⟨0, 0⟩
def one : R5 := ⟨1, 0⟩
def alpha : R5 := ⟨0, 1⟩
def ofInt (x : Int) : R5 := ⟨x, 0⟩

def add (x y : R5) : R5 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : R5) : R5 := ⟨-x.a, -x.b⟩
def mul (x y : R5) : R5 := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a + 3 * (x.b * y.b)⟩

instance : CRing R5 where
  zero := R5.zero
  one := R5.one
  add := R5.add
  neg := R5.neg
  mul := R5.mul
  add_assoc x y z := by ext <;> simp [add] <;> omega
  add_comm x y := by ext <;> simp [add] <;> omega
  zero_add x := by ext <;> simp [add, zero]
  neg_add_cancel x := by ext <;> simp [add, neg, zero] <;> omega
  mul_assoc x y z := by
    ext
    · simp only [mul]
      simp [Int.mul_add, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega
    · simp only [mul]
      simp [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega
  mul_comm x y := by
    ext <;> simp only [mul]
    · rw [Int.mul_comm x.a y.a, Int.mul_comm x.b y.b]
    · rw [Int.mul_comm x.a y.b, Int.mul_comm x.b y.a, Int.mul_comm x.b y.b]; omega
  one_mul x := by ext <;> simp [mul, one]
  left_distrib x y z := by
    ext <;> simp only [mul, add]
    · simp [Int.mul_add]; omega
    · simp [Int.mul_add]; omega

theorem ofInt_eq_cring (x : Int) : R5.ofInt x = CRing.ofInt (R := R5) x := by
  have hnat : ∀ n : Nat, R5.ofInt (n : Int) = CRing.ofNat (R := R5) n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      show R5.ofInt ((k + 1 : Nat) : Int) = R5.add (CRing.ofNat (R := R5) k) R5.one
      rw [← ih]; ext <;> simp [ofInt, add, one] <;> omega
  cases x with
  | ofNat n => exact hnat n
  | negSucc n =>
    show R5.ofInt (Int.negSucc n) = R5.neg (CRing.ofNat (R := R5) (n + 1))
    rw [← hnat (n + 1)]; ext <;> simp [ofInt, neg] <;> omega

theorem ofInt_injective {x y : Int} (h : R5.ofInt x = R5.ofInt y) : x = y := by
  exact congrArg R5.a h

theorem ofInt_add (x y : Int) : R5.ofInt (x + y) = CRing.add (R5.ofInt x) (R5.ofInt y) := by
  ext <;> simp [ofInt, CRing.add, R5.add]

theorem ofInt_mul (x y : Int) : R5.ofInt (x * y) = CRing.mul (R5.ofInt x) (R5.ofInt y) := by
  ext <;> simp [ofInt, CRing.mul, R5.mul]

/-- The element `δ = 3 - 2α` satisfies `δ² = 5`. -/
def delta : R5 := ⟨3, -2⟩

theorem delta_sq : CRing.mul delta delta = R5.ofInt 5 := by
  ext <;> decide

/-- Cancellation of non-zero integer scalars in `R5`. -/
theorem mul_ofInt_cancel {c : Int} (hc : c ≠ 0) {x y : R5}
    (h : CRing.mul (R5.ofInt c) x = CRing.mul (R5.ofInt c) y) : x = y := by
  have ha := congrArg R5.a h
  have hb := congrArg R5.b h
  simp only [CRing.mul, R5.mul, R5.ofInt, Int.zero_mul, Int.sub_zero, Int.add_zero, Int.mul_zero] at ha hb
  ext
  · exact Int.eq_of_mul_eq_mul_left hc ha
  · exact Int.eq_of_mul_eq_mul_left hc hb

/-- Cancellation of `δ^k` in `R5` (via `δ² = 5`). -/
theorem mul_delta_pow_cancel (k : Nat) {x y : R5}
    (h : CRing.mul (CRing.pow delta k) x = CRing.mul (CRing.pow delta k) y) : x = y := by
  have hpow : ∀ n : Nat, CRing.pow (R5.ofInt 5) n = R5.ofInt ((5 : Int) ^ n) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [CRing.pow_succ, ih, ← ofInt_mul, Int.pow_succ]
  have h5 : ∀ n : Nat, ((5 : Int) ^ n) ≠ 0 := by
    intro n
    induction n with
    | zero => decide
    | succ m ih =>
      rw [Int.pow_succ]
      intro hz
      rcases Int.mul_eq_zero.mp hz with h1 | h2
      · exact ih h1
      · omega
  have h2 : CRing.mul (CRing.pow delta k) (CRing.mul (CRing.pow delta k) x) =
            CRing.mul (CRing.pow delta k) (CRing.mul (CRing.pow delta k) y) :=
    congrArg (CRing.mul (CRing.pow delta k)) h
  rw [← CRing.mul_assoc, ← CRing.mul_assoc, ← CRing.mul_pow, delta_sq, hpow k] at h2
  exact mul_ofInt_cancel (h5 k) h2

end R5

/-! ### Ring homomorphisms -/

structure RingHom (R S : Type) [CRing R] [CRing S] where
  toFun : R → S
  map_zero : toFun CRing.zero = CRing.zero
  map_one : toFun CRing.one = CRing.one
  map_add : ∀ a b, toFun (CRing.add a b) = CRing.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (CRing.mul a b) = CRing.mul (toFun a) (toFun b)

theorem RingHom.map_neg {R S : Type} [CRing R] [CRing S] (φ : RingHom R S) (a : R) :
    φ.toFun (CRing.neg a) = CRing.neg (φ.toFun a) := by
  symm
  apply CRing.neg_eq_of_add_eq_zero
  rw [← φ.map_add, CRing.add_neg_cancel, φ.map_zero]

def intToR5 : RingHom Int R5 where
  toFun := R5.ofInt
  map_zero := rfl
  map_one := rfl
  map_add := R5.ofInt_add
  map_mul := R5.ofInt_mul

/-! ### Finite Sums and Finite Products over `Fin n` -/

def finSum {R : Type} [CRing R] : {n : Nat} → (Fin n → R) → R
  | 0, _ => CRing.zero
  | _ + 1, f => CRing.add (finSum (fun i => f i.castSucc)) (f (Fin.last _))

def finProd {R : Type} [CRing R] : {n : Nat} → (Fin n → R) → R
  | 0, _ => CRing.one
  | _ + 1, f => CRing.mul (finProd (fun i => f i.castSucc)) (f (Fin.last _))

section FinSumProd

variable {R : Type} [CRing R]

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (CRing.zero : R)) = CRing.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finSum, ih, CRing.zero_add]

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun i => CRing.add (f i) (g i)) = CRing.add (finSum f) (finSum g) := by
  induction n with
  | zero => simp [finSum, CRing.zero_add]
  | succ k ih =>
    simp only [finSum, ih]
    rw [CRing.add_assoc, ← CRing.add_assoc (finSum (fun i : Fin k => g i.castSucc)),
        CRing.add_comm (finSum (fun i : Fin k => g i.castSucc)) (f (Fin.last k)),
        CRing.add_assoc (f (Fin.last k)), ← CRing.add_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → R) :
    finSum (fun i => CRing.neg (f i)) = CRing.neg (finSum f) := by
  induction n with
  | zero => simp [finSum, CRing.neg_zero]
  | succ k ih => simp only [finSum, ih, CRing.neg_add]

theorem finSum_sub {n : Nat} (f g : Fin n → R) :
    finSum (fun i => CRing.sub (f i) (g i)) = CRing.sub (finSum f) (finSum g) := by
  unfold CRing.sub
  rw [finSum_add, finSum_neg]

theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    CRing.mul c (finSum f) = finSum (fun i => CRing.mul c (f i)) := by
  induction n with
  | zero => simp [finSum, CRing.mul_zero]
  | succ k ih => simp only [finSum, CRing.left_distrib, ih]

theorem finSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    CRing.mul (finSum f) c = finSum (fun i => CRing.mul (f i) c) := by
  rw [CRing.mul_comm, finSum_mul_left]
  exact finSum_congr (fun i => CRing.mul_comm c (f i))

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → R) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ k ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

theorem finSum_single {n : Nat} (k : Fin n) (f : Fin n → R)
    (h : ∀ i, i ≠ k → f i = CRing.zero) : finSum f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSum]
    by_cases hk : k = Fin.last m
    · subst hk
      have hz : finSum (fun i : Fin m => f i.castSucc) = CRing.zero := by
        rw [← finSum_zero m]
        apply finSum_congr
        intro i
        apply h
        intro heq
        have := congrArg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
      rw [hz, CRing.zero_add]
    · have hlt : k.val < m := by
        have := k.isLt
        have hne : k.val ≠ m := fun hv => hk (Fin.ext hv)
        omega
      let k' : Fin m := ⟨k.val, hlt⟩
      have hk' : k'.castSucc = k := Fin.ext rfl
      have hlast : f (Fin.last m) = CRing.zero := h (Fin.last m) (Ne.symm hk)
      rw [hlast, CRing.add_zero]
      have ih' := ih k' (fun i => f i.castSucc) (fun i hi => by
        apply h
        intro heq
        apply hi
        exact Fin.ext (by simpa using congrArg Fin.val (heq.trans hk'.symm)))
      rw [ih', hk']

theorem finSum_ite_eq {n : Nat} (k : Fin n) (v : R) :
    finSum (fun i : Fin n => if i = k then v else CRing.zero) = v := by
  rw [finSum_single k]
  · simp
  · intro i hi; simp [hi]

theorem finSum_ite_eq' {n : Nat} (k : Fin n) (v : R) :
    finSum (fun i : Fin n => if k = i then v else CRing.zero) = v := by
  rw [finSum_single k]
  · simp
  · intro i hi; simp [Ne.symm hi]

theorem finSum_hom {S : Type} [CRing S] (φ : RingHom R S) {n : Nat} (f : Fin n → R) :
    φ.toFun (finSum f) = finSum (fun i => φ.toFun (f i)) := by
  induction n with
  | zero => exact φ.map_zero
  | succ k ih => simp only [finSum, φ.map_add, ih]

theorem finProd_one (n : Nat) : finProd (fun _ : Fin n => (CRing.one : R)) = CRing.one := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finProd, ih, CRing.one_mul]

theorem finProd_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finProd f = finProd g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finProd]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finProd_mul {n : Nat} (f g : Fin n → R) :
    finProd (fun i => CRing.mul (f i) (g i)) = CRing.mul (finProd f) (finProd g) := by
  induction n with
  | zero => simp [finProd, CRing.one_mul]
  | succ k ih =>
    simp only [finProd, ih]
    rw [CRing.mul_assoc, ← CRing.mul_assoc (finProd (fun i : Fin k => g i.castSucc)),
        CRing.mul_comm (finProd (fun i : Fin k => g i.castSucc)) (f (Fin.last k)),
        CRing.mul_assoc (f (Fin.last k)), ← CRing.mul_assoc]

theorem finProd_const (n : Nat) (c : R) :
    finProd (fun _ : Fin n => c) = CRing.pow c n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [finProd, ih, CRing.pow_succ]

theorem finProd_zero_of_exists {n : Nat} {f : Fin n → R} (k : Fin n) (hk : f k = CRing.zero) :
    finProd f = CRing.zero := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finProd]
    by_cases hlast : k = Fin.last m
    · rw [← hlast, hk, CRing.mul_zero]
    · have hlt : k.val < m := by
        have := k.isLt; have hne : k.val ≠ m := fun hv => hlast (Fin.ext hv); omega
      rw [ih ⟨k.val, hlt⟩ hk, CRing.zero_mul]

theorem finProd_hom {S : Type} [CRing S] (φ : RingHom R S) {n : Nat} (f : Fin n → R) :
    φ.toFun (finProd f) = finProd (fun i => φ.toFun (f i)) := by
  induction n with
  | zero => exact φ.map_one
  | succ k ih => simp only [finProd, φ.map_mul, ih]

/-- Split a sum over `Fin (m + n)` into `Fin m` and `Fin n`. -/
theorem finSum_append {m n : Nat} (f : Fin (m + n) → R) :
    finSum f = CRing.add
      (finSum (fun i : Fin m => f ⟨i.val, by omega⟩))
      (finSum (fun j : Fin n => f ⟨m + j.val, by omega⟩)) := by
  induction n with
  | zero =>
    simp only [finSum, CRing.add_zero]
    rfl
  | succ k ih =>
    have hstep : finSum f =
        CRing.add (finSum (fun i : Fin (m + k) => f ⟨i.val, by omega⟩))
                  (f ⟨m + k, by omega⟩) := rfl
    rw [hstep, ih (fun i : Fin (m + k) => f ⟨i.val, by omega⟩)]
    simp only [finSum, Fin.val_castSucc, Fin.val_last]
    rw [CRing.add_assoc]

/-- Split a product over `Fin (m + n)` into `Fin m` and `Fin n`. -/
theorem finProd_append {m n : Nat} (f : Fin (m + n) → R) :
    finProd f = CRing.mul
      (finProd (fun i : Fin m => f ⟨i.val, by omega⟩))
      (finProd (fun j : Fin n => f ⟨m + j.val, by omega⟩)) := by
  induction n with
  | zero =>
    simp only [finProd, CRing.mul_one]
    rfl
  | succ k ih =>
    have hstep : finProd f =
        CRing.mul (finProd (fun i : Fin (m + k) => f ⟨i.val, by omega⟩))
                  (f ⟨m + k, by omega⟩) := rfl
    rw [hstep, ih (fun i : Fin (m + k) => f ⟨i.val, by omega⟩)]
    simp only [finProd, Fin.val_castSucc, Fin.val_last]
    rw [CRing.mul_assoc]

/-- Remove element `k` from `Fin (n + 1)` by shifting elements above `k` down. -/
def finSuccAbove {n : Nat} (k : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem finSuccAbove_ne {n : Nat} (k : Fin (n + 1)) (i : Fin n) :
    finSuccAbove k i ≠ k := by
  unfold finSuccAbove
  split <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega

theorem finSuccAbove_injective {n : Nat} (k : Fin (n + 1)) :
    ∀ i j : Fin n, finSuccAbove k i = finSuccAbove k j → i = j := by
  intro i j h
  unfold finSuccAbove at h
  have hv := congrArg Fin.val h
  split at hv <;> split at hv <;> dsimp at hv <;> exact Fin.ext (by omega)

/-- Pull out term `k` from `finSum` over `Fin (n + 1)`. -/
theorem finSum_extract {n : Nat} (k : Fin (n + 1)) (f : Fin (n + 1) → R) :
    finSum f = CRing.add (f k) (finSum (fun i : Fin n => f (finSuccAbove k i))) := by
  induction n with
  | zero =>
    have hk : k = Fin.last 0 := Fin.ext (by omega)
    subst hk
    simp [finSum, CRing.zero_add, CRing.add_zero]
  | succ m ih =>
    by_cases hlast : k = Fin.last (m + 1)
    · subst hlast
      change CRing.add (finSum (fun i : Fin (m + 1) => f i.castSucc)) (f (Fin.last (m + 1))) = _
      rw [CRing.add_comm]
      congr 1
      apply finSum_congr
      intro i
      unfold finSuccAbove
      have hlt : i.val < (Fin.last (m + 1)).val := i.isLt
      simp only [hlt, ↓reduceIte]
      rfl
    · have hlt : k.val < m + 1 := by
        have := k.isLt; have hne : k.val ≠ m + 1 := fun hv => hlast (Fin.ext hv); omega
      let k' : Fin (m + 1) := ⟨k.val, hlt⟩
      change CRing.add (finSum (fun i : Fin (m + 1) => f i.castSucc)) (f (Fin.last (m + 1))) =
             CRing.add (f k) (CRing.add (finSum (fun i : Fin m => f (finSuccAbove k i.castSucc)))
                                        (f (finSuccAbove k (Fin.last m))))
      rw [ih k' (fun i => f i.castSucc)]
      have hfk : f k'.castSucc = f k := by congr 1
      have hlast_above : finSuccAbove k (Fin.last m) = Fin.last (m + 1) := by
        unfold finSuccAbove
        have hge : ¬ (m < k.val) := by omega
        simp only [Fin.val_last, hge, ↓reduceIte]
        exact Fin.ext rfl
      rw [hfk, hlast_above, CRing.add_assoc]
      congr 1
      congr 1
      apply finSum_congr
      intro i
      congr 1
      unfold finSuccAbove
      simp only [Fin.val_castSucc]
      split <;> exact Fin.ext rfl

/-- Pull out factor `k` from `finProd` over `Fin (n + 1)`. -/
theorem finProd_extract {n : Nat} (k : Fin (n + 1)) (f : Fin (n + 1) → R) :
    finProd f = CRing.mul (f k) (finProd (fun i : Fin n => f (finSuccAbove k i))) := by
  induction n with
  | zero =>
    have hk : k = Fin.last 0 := Fin.ext (by omega)
    subst hk
    simp [finProd, CRing.one_mul, CRing.mul_one]
  | succ m ih =>
    by_cases hlast : k = Fin.last (m + 1)
    · subst hlast
      change CRing.mul (finProd (fun i : Fin (m + 1) => f i.castSucc)) (f (Fin.last (m + 1))) = _
      rw [CRing.mul_comm]
      congr 1
      apply finProd_congr
      intro i
      unfold finSuccAbove
      have hlt : i.val < (Fin.last (m + 1)).val := i.isLt
      simp only [hlt, ↓reduceIte]
      rfl
    · have hlt : k.val < m + 1 := by
        have := k.isLt; have hne : k.val ≠ m + 1 := fun hv => hlast (Fin.ext hv); omega
      let k' : Fin (m + 1) := ⟨k.val, hlt⟩
      change CRing.mul (finProd (fun i : Fin (m + 1) => f i.castSucc)) (f (Fin.last (m + 1))) =
             CRing.mul (f k) (CRing.mul (finProd (fun i : Fin m => f (finSuccAbove k i.castSucc)))
                                        (f (finSuccAbove k (Fin.last m))))
      rw [ih k' (fun i => f i.castSucc)]
      have hfk : f k'.castSucc = f k := by congr 1
      have hlast_above : finSuccAbove k (Fin.last m) = Fin.last (m + 1) := by
        unfold finSuccAbove
        have hge : ¬ (m < k.val) := by omega
        simp only [Fin.val_last, hge, ↓reduceIte]
        exact Fin.ext rfl
      rw [hfk, hlast_above, CRing.mul_assoc]
      congr 1
      congr 1
      apply finProd_congr
      intro i
      congr 1
      unfold finSuccAbove
      simp only [Fin.val_castSucc]
      split <;> exact Fin.ext rfl

/-- Reindexing `finSum` by a bijection `e : Fin n → Fin n`. -/
theorem finSum_bij {n : Nat} (e : Fin n → Fin n) (eInv : Fin n → Fin n)
    (hl : ∀ i, eInv (e i) = i) (hr : ∀ j, e (eInv j) = j) (f : Fin n → R) :
    finSum (fun i => f (e i)) = finSum f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    let k := e (Fin.last m)
    rw [finSum_extract k f]
    simp only [finSum]
    rw [CRing.add_comm]
    congr 1
    -- Define bijection between `Fin m` and `Fin m` via `finSuccAbove k`
    let g : Fin m → Fin m := fun i =>
      let y := e i.castSucc
      if h : y.val < k.val then ⟨y.val, by omega⟩
      else ⟨y.val - 1, by
        have hne : y ≠ k := by
          intro heq
          have := congrArg eInv heq
          rw [hl, hl] at this
          have := congrArg Fin.val this
          simp only [Fin.val_castSucc, Fin.val_last] at this
          omega
        have : y.val ≠ k.val := fun hv => hne (Fin.ext hv)
        have := y.isLt
        omega⟩
    let gInv : Fin m → Fin m := fun j =>
      let x := eInv (finSuccAbove k j)
      ⟨x.val, by
        have hne : x ≠ Fin.last m := by
          intro heq
          have := congrArg e heq
          rw [hr] at this
          exact finSuccAbove_ne k j this
        have := x.isLt
        have : x.val ≠ m := fun hv => hne (Fin.ext hv)
        omega⟩
    have hg_above : ∀ i : Fin m, finSuccAbove k (g i) = e i.castSucc := by
      intro i
      dsimp only [g, finSuccAbove]
      have hne : e i.castSucc ≠ k := by
        intro heq
        have := congrArg eInv heq
        rw [hl, hl] at this
        have := congrArg Fin.val this
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
      have hnev : (e i.castSucc).val ≠ k.val := fun hv => hne (Fin.ext hv)
      by_cases hlt : (e i.castSucc).val < k.val
      · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      · have hnot : ¬ ((e i.castSucc).val - 1 < k.val) := by omega
        simp only [hlt, ↓reduceDIte, hnot, ↓reduceIte]
        apply Fin.ext; dsimp only; omega
    have hgl : ∀ i : Fin m, gInv (g i) = i := by
      intro i
      apply Fin.ext
      dsimp only [gInv]
      rw [hg_above i, hl]
      rfl
    have hgr : ∀ j : Fin m, g (gInv j) = j := by
      intro j
      apply finSuccAbove_injective k
      rw [hg_above]
      have hcast : (gInv j).castSucc = eInv (finSuccAbove k j) := Fin.ext rfl
      rw [hcast, hr]
    rw [← ih g gInv hgl hgr (fun j => f (finSuccAbove k j))]
    apply finSum_congr
    intro i
    rw [hg_above i]

/-- Reindexing `finProd` by a bijection `e : Fin n → Fin n`. -/
theorem finProd_bij {n : Nat} (e : Fin n → Fin n) (eInv : Fin n → Fin n)
    (hl : ∀ i, eInv (e i) = i) (hr : ∀ j, e (eInv j) = j) (f : Fin n → R) :
    finProd (fun i => f (e i)) = finProd f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    let k := e (Fin.last m)
    rw [finProd_extract k f]
    simp only [finProd]
    rw [CRing.mul_comm]
    congr 1
    let g : Fin m → Fin m := fun i =>
      let y := e i.castSucc
      if h : y.val < k.val then ⟨y.val, by omega⟩
      else ⟨y.val - 1, by
        have hne : y ≠ k := by
          intro heq
          have := congrArg eInv heq
          rw [hl, hl] at this
          have := congrArg Fin.val this
          simp only [Fin.val_castSucc, Fin.val_last] at this
          omega
        have : y.val ≠ k.val := fun hv => hne (Fin.ext hv)
        have := y.isLt
        omega⟩
    let gInv : Fin m → Fin m := fun j =>
      let x := eInv (finSuccAbove k j)
      ⟨x.val, by
        have hne : x ≠ Fin.last m := by
          intro heq
          have := congrArg e heq
          rw [hr] at this
          exact finSuccAbove_ne k j this
        have := x.isLt
        have : x.val ≠ m := fun hv => hne (Fin.ext hv)
        omega⟩
    have hg_above : ∀ i : Fin m, finSuccAbove k (g i) = e i.castSucc := by
      intro i
      dsimp only [g, finSuccAbove]
      have hne : e i.castSucc ≠ k := by
        intro heq
        have := congrArg eInv heq
        rw [hl, hl] at this
        have := congrArg Fin.val this
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
      have hnev : (e i.castSucc).val ≠ k.val := fun hv => hne (Fin.ext hv)
      by_cases hlt : (e i.castSucc).val < k.val
      · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      · have hnot : ¬ ((e i.castSucc).val - 1 < k.val) := by omega
        simp only [hlt, ↓reduceDIte, hnot, ↓reduceIte]
        apply Fin.ext; dsimp only; omega
    have hgl : ∀ i : Fin m, gInv (g i) = i := by
      intro i; apply Fin.ext; dsimp only [gInv]; rw [hg_above i, hl]; rfl
    have hgr : ∀ j : Fin m, g (gInv j) = j := by
      intro j; apply finSuccAbove_injective k; rw [hg_above]
      have hcast : (gInv j).castSucc = eInv (finSuccAbove k j) := Fin.ext rfl
      rw [hcast, hr]
    rw [← ih g gInv hgl hgr (fun j => f (finSuccAbove k j))]
    apply finProd_congr
    intro i
    rw [hg_above i]

/-- General bijection between `Fin m` and `Fin n` (forces `m = n` implicitly via casting). -/
theorem finSum_eq_of_bij {m n : Nat} (hmn : m = n) (f : Fin m → R) (g : Fin n → R)
    (e : Fin m → Fin n) (eInv : Fin n → Fin m)
    (hl : ∀ i, eInv (e i) = i) (hr : ∀ j, e (eInv j) = j)
    (hfg : ∀ i, f i = g (e i)) : finSum f = finSum g := by
  subst hmn
  rw [finSum_congr hfg]
  exact finSum_bij e eInv hl hr g

theorem finProd_eq_of_bij {m n : Nat} (hmn : m = n) (f : Fin m → R) (g : Fin n → R)
    (e : Fin m → Fin n) (eInv : Fin n → Fin m)
    (hl : ∀ i, eInv (e i) = i) (hr : ∀ j, e (eInv j) = j)
    (hfg : ∀ i, f i = g (e i)) : finProd f = finProd g := by
  subst hmn
  rw [finProd_congr hfg]
  exact finProd_bij e eInv hl hr g

/-- Distributivity of `finProd` over `finSum` (Wait: needed for Leibniz/Matrix-Tree). -/
theorem finProd_add_expand {n : Nat} (a b : Fin n → R) :
    finProd (fun i => CRing.add (a i) (b i)) =
    finSum (fun mask : Fin (2 ^ n) =>
      finProd (fun i : Fin n => if (mask.val / 2 ^ i.val) % 2 = 0 then a i else b i)) := by
  induction n with
  | zero =>
    simp [finProd, finSum, CRing.zero_add]
  | succ k ih =>
    simp only [finProd]
    rw [ih (fun i => a i.castSucc) (fun i => b i.castSucc)]
    rw [CRing.left_distrib, finSum_mul_right, finSum_mul_right]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
    have hsplit : ∀ (F : Fin (2 ^ (k + 1)) → R),
        finSum F = CRing.add
          (finSum (fun m : Fin (2 ^ k) => F ⟨m.val, by omega⟩))
          (finSum (fun m : Fin (2 ^ k) => F ⟨2 ^ k + m.val, by omega⟩)) := by
      intro F
      let F' : Fin (2 ^ k + 2 ^ k) → R := fun x => F ⟨x.val, by omega⟩
      have h1 : finSum F = finSum F' := by
        apply finSum_eq_of_bij hpow F F' (fun x => ⟨x.val, by omega⟩) (fun x => ⟨x.val, by omega⟩)
        · intro i; exact Fin.ext rfl
        · intro j; exact Fin.ext rfl
        · intro i; rfl
      rw [h1, finSum_append]
    rw [hsplit]
    congr 1
    · apply finSum_congr
      intro m
      have hdiv0 : m.val / 2 ^ k = 0 := Nat.div_eq_of_lt m.isLt
      change CRing.mul _ (a (Fin.last k)) =
             CRing.mul _ (if m.val / 2 ^ k % 2 = 0 then a (Fin.last k) else b (Fin.last k))
      simp only [hdiv0, Nat.zero_mod, ↓reduceIte]
      rfl
    · apply finSum_congr
      intro m
      have hdiv1 : (2 ^ k + m.val) / 2 ^ k = 1 := by
        rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt m.isLt]
      change CRing.mul _ (b (Fin.last k)) =
             CRing.mul _ (if (2 ^ k + m.val) / 2 ^ k % 2 = 0 then a (Fin.last k) else b (Fin.last k))
      simp only [hdiv1]
      have hne : ¬ (1 % 2 = 0) := by omega
      simp only [hne, ↓reduceIte]
      congr 1
      apply finProd_congr
      intro i
      have hq : 2 ^ k = 2 ^ i.val * 2 ^ (k - i.val) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have hpos : 0 < 2 ^ i.val := Nat.two_pow_pos i.val
      have hdiv_add : (2 ^ k + m.val) / 2 ^ i.val = 2 ^ (k - i.val) + m.val / 2 ^ i.val := by
        have hstep := Nat.mul_add_div hpos (2 ^ (k - i.val)) m.val
        rwa [← hq] at hstep
      have heven : 2 ^ (k - i.val) % 2 = 0 := by
        have hkpos : k - i.val = (k - i.val - 1) + 1 := by omega
        rw [hkpos, Nat.pow_succ]
        omega
      simp only [Fin.val_castSucc, hdiv_add]
      have hmod : (2 ^ (k - i.val) + m.val / 2 ^ i.val) % 2 = (m.val / 2 ^ i.val) % 2 := by omega
      rw [hmod]

end FinSumProd

end A400778
