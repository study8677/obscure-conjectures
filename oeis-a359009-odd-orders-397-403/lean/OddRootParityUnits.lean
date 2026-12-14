import OddRootIntegralSpan

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion
local notation "R" => RatCompletion
local notation "𝟙" => (Point.one : Point R)
local notation "𝟘" => (⟨0,0⟩ : Point R)
local infixl:70 " *ₚ " => turn
local infixl:65 " +ₚ " => Point.add
local infixl:65 " -ₚ " => Point.sub

theorem root_mul_scale (p q : Point R) (s : R) : (scale s p) *ₚ q=scale s (p *ₚ q) := by
  apply point_ext_rc <;> grind [turn,Point.cmul,scale]

theorem RootEven.add {n} {P : Polygon n} {p q : Point R}
    (a : RootEven P p) (b : RootEven P q) : RootEven P (p +ₚ q) := by
  obtain ⟨r,ri,rfl⟩ := a
  obtain ⟨s,si,rfl⟩ := b
  exact ⟨r +ₚ s,ri.add si,by apply point_ext_rc <;> grind [scale,Point.add]⟩

theorem RootEven.sub {n} {P : Polygon n} {p q : Point R}
    (a : RootEven P p) (b : RootEven P q) : RootEven P (p -ₚ q) := by
  obtain ⟨r,ri,rfl⟩ := a
  obtain ⟨s,si,rfl⟩ := b
  exact ⟨r -ₚ s,ri.sub si,by apply point_ext_rc <;> grind [scale,Point.sub]⟩

theorem RootEven.mul {n} {P : Polygon n} {p q : Point R}
    (a : RootEven P p) (b : RootIntegral P q) : RootEven P (p *ₚ q) := by
  obtain ⟨r,ri,rfl⟩ := a
  exact ⟨r *ₚ q,ri.mul b,root_mul_scale _ _ _⟩

theorem RootEven.zero {n} (P : Polygon n) : RootEven P 𝟘 :=
  ⟨𝟘,.zero,by apply point_ext_rc <;> grind [scale]⟩

def RootParityUnit {n} (P : Polygon n) (p : Point R) : Prop :=
  ∃ q, RootIntegral P q ∧ RootEven P (p *ₚ q -ₚ 𝟙)

theorem RootParityUnit.mul {n} {P : Polygon n} {p q : Point R}
    (a : RootParityUnit P p) (b : RootParityUnit P q) (qi : RootIntegral P q) :
    RootParityUnit P (p *ₚ q) := by
  obtain ⟨r,ri,ar⟩ := a
  obtain ⟨s,si,bs⟩ := b
  refine ⟨r *ₚ s,ri.mul si,?_⟩
  have z := (ar.mul (qi.mul si)).add bs
  have e : (p *ₚ r -ₚ 𝟙) *ₚ (q *ₚ s) +ₚ (q *ₚ s -ₚ 𝟙)=p *ₚ q *ₚ (r *ₚ s) -ₚ 𝟙 := by
    apply point_ext_rc <;> grind [turn,Point.cmul,Point.add,Point.sub,Point.one]
  rwa [e] at z

theorem RootParityUnit.add_even {n} {P : Polygon n} {p q : Point R}
    (a : RootParityUnit P p) (b : RootEven P q) : RootParityUnit P (p +ₚ q) := by
  obtain ⟨r,ri,ar⟩ := a
  refine ⟨r,ri,?_⟩
  have z := ar.add (b.mul ri)
  have e : p *ₚ r -ₚ 𝟙 +ₚ q *ₚ r=(p +ₚ q) *ₚ r -ₚ 𝟙 := by
    apply point_ext_rc <;> grind [turn,Point.cmul,Point.add,Point.sub,Point.one]
  rwa [e] at z

theorem RootParityUnit.not_even {n} {P : Polygon n} (hn : 0<n) {p : Point R}
    (a : RootParityUnit P p) (h : RootEven P p) : False := by
  obtain ⟨r,ri,ar⟩ := a
  have z := (h.mul ri).sub ar
  have eq : p *ₚ r -ₚ (p *ₚ r -ₚ 𝟙)=𝟙 := by
    apply point_ext_rc <;> grind [Point.sub]
  rw [eq] at z
  exact RootEven.one_false P hn z

theorem Polygon.conj_vert {n} (P : Polygon n) (i : Fin n) :
    conj (P.vert i)=P.vert (oddUnshift i ⟨0,Nat.zero_lt_of_lt i.isLt⟩) := by
  apply turn_injective (P.vert i) (P.vert_unit i)
  rw [rootTurn_comm (P.vert i) _,turn_conj_unit _ (P.vert_unit i),←P.shift_vert,oddUnshift_right]
  rfl

theorem RootParityUnit.vertex {n} (P : Polygon n) (i : Fin n) :
    RootParityUnit P (P.vert i) := by
  refine ⟨conj (P.vert i),P.conj_vert i ▸ RootIntegral.vertex _,?_⟩
  rw [rootTurn_comm,turn_conj_unit _ (P.vert_unit i)]
  have e : 𝟙 -ₚ 𝟙=𝟘 := by apply point_ext_rc <;> grind [Point.sub,Point.one]
  exact e ▸ RootEven.zero P

noncomputable def oddGeom (u : Point R) : Nat→Point R
  | 0 => 𝟘
  | k+1 => oddGeom u k +ₚ u.cpow k

noncomputable def oddCoeff (u : Point R) : Nat→Point R
  | 0 => 𝟘
  | k+1 => oddCoeff u k +ₚ oddGeom u k

noncomputable def oddNumber : Nat→Point R
  | 0 => 𝟘
  | k+1 => oddNumber k +ₚ 𝟙

theorem oddNumber_add (a b : Nat) : oddNumber (a+b)=oddNumber a +ₚ oddNumber b := by
  induction b with
  | zero => apply point_ext_rc <;> grind [oddNumber,Point.add]
  | succ b ih =>
    rw [Nat.add_succ,oddNumber,oddNumber,ih]
    apply point_ext_rc <;> grind [Point.add]

theorem oddNumber_odd (k : Nat) : oddNumber (k+k+1)=𝟙 +ₚ scale 2 (oddNumber k) := by
  rw [oddNumber,oddNumber_add]
  apply point_ext_rc <;> grind [Point.add,scale]

theorem oddNumber_int {n} (P : Polygon n) (hn : 0<n) (k : Nat) : RootIntegral P (oddNumber k) := by
  induction k with
  | zero => exact .zero
  | succ k ih => exact .add ih (.one P hn)

theorem oddGeom_int {n} {P : Polygon n} (hn : 0<n) {u : Point R} (h : RootIntegral P u)
    (k : Nat) : RootIntegral P (oddGeom u k) := by
  have pw (j : Nat) : RootIntegral P (u.cpow j) := by
    induction j with
    | zero => exact .one P hn
    | succ j ih => exact ih.mul h
  induction k with
  | zero => exact .zero
  | succ k ih => exact ih.add (pw k)

theorem oddCoeff_int {n} {P : Polygon n} (hn : 0<n) {u : Point R} (h : RootIntegral P u)
    (k : Nat) : RootIntegral P (oddCoeff u k) := by
  induction k with
  | zero => exact .zero
  | succ k ih => exact ih.add (oddGeom_int hn h k)

theorem oddGeom_mul (u : Point R) (k : Nat) :
    (u -ₚ 𝟙) *ₚ oddGeom u k=u.cpow k -ₚ 𝟙 := by
  induction k with
  | zero => apply point_ext_rc <;> grind [oddGeom,Point.cpow,Point.one,Point.sub,turn,Point.cmul]
  | succ k ih =>
    rw [oddGeom,turn_distrib_add,ih]
    change u.cpow k -ₚ 𝟙 +ₚ (u -ₚ 𝟙) *ₚ u.cpow k=u.cpow k *ₚ u -ₚ 𝟙
    apply point_ext_rc <;> grind [turn,Point.cmul,Point.add,Point.sub,Point.one]

theorem oddGeom_coeff (u : Point R) (k : Nat) :
    oddGeom u k -ₚ oddNumber k=(u -ₚ 𝟙) *ₚ oddCoeff u k := by
  induction k with
  | zero => apply point_ext_rc <;> grind [oddGeom,oddNumber,oddCoeff,Point.one,Point.sub,turn,Point.cmul]
  | succ k ih =>
    rw [oddGeom,oddNumber,oddCoeff,turn_distrib_add,←ih,oddGeom_mul]
    apply point_ext_rc <;> grind [Point.add,Point.sub]

theorem turn_zero_left_injective (a b : Point R) (ne : a≠𝟘) (h : a *ₚ b=𝟘) : b=𝟘 := by
  have nz : a.x≠0 ∨ a.y≠0 := by
    by_cases l : a.x=0
    · right;intro r;exact ne (point_ext_rc _ _ l r)
    · exact Or.inl l
  have an : a.normSq≠0 := by have := norm_positive_of_nonzero_coord a nz;grind
  have hx := congrArg Point.x h
  have hy := congrArg Point.y h
  have x : a.normSq*b.x=0 := by grind [Point.normSq,turn,Point.cmul]
  have y : a.normSq*b.y=0 := by grind [Point.normSq,turn,Point.cmul]
  exact point_ext_rc _ _ (zero_factor_right _ _ an x) (zero_factor_right _ _ an y)

theorem Polygon.vert_period {n} (P : Polygon n) (i : Fin n) : (P.vert i).cpow n=𝟙 := by
  have power (k : Nat) : (P.vert i).cpow k=P.gen.cpow (i.val*k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (P.vert i).cpow k *ₚ P.vert i=P.gen.cpow (i.val*(k+1))
      rw [ih,Nat.mul_succ,turn_pows]
      rfl
  rw [power,Nat.mul_comm,P.gen_pow_multiple]

theorem Polygon.vertex_sub_one_unit {n} (P : Polygon n) (odd : n%2=1) (i : Fin n)
    (ne : P.vert i≠𝟙) : RootParityUnit P (P.vert i -ₚ 𝟙) := by
  let u := P.vert i
  have h : (u -ₚ 𝟙) *ₚ oddGeom u n=𝟘 := by
    rw [oddGeom_mul,P.vert_period i]
    apply point_ext_rc <;> grind [Point.sub,Point.one]
  have ne' : u -ₚ 𝟙≠𝟘 := by
    intro z
    have x := congrArg Point.x z
    have y := congrArg Point.y z
    exact ne (by apply point_ext_rc <;> grind [Point.sub,Point.one])
  have g := turn_zero_left_injective _ _ ne' h
  have e := oddGeom_coeff u n
  rw [g] at e
  have hn : 0<n := Nat.zero_lt_of_lt i.isLt
  refine ⟨𝟘 -ₚ oddCoeff u n,.sub .zero (oddCoeff_int hn (.vertex i) n),?_⟩
  let k := n/2
  have nk : n=k+k+1 := by unfold k;omega
  have nn : oddNumber n=𝟙 +ₚ scale 2 (oddNumber k) := by rw [nk,oddNumber_odd]
  refine ⟨oddNumber k,oddNumber_int P hn k,?_⟩
  rw [turn_distrib_sub,turn_keeps_origin,←e,nn]
  apply point_ext_rc <;> grind [Point.add,Point.sub,Point.one]

theorem Polygon.root_diff_unit {n} (P : Polygon n) (odd : n%2=1) (i j : Fin n) (ne : i≠j) :
    RootParityUnit P (P.vert i -ₚ P.vert j) := by
  let k := oddUnshift j i
  have e : P.vert j *ₚ P.vert k=P.vert i := by rw [←P.shift_vert,oddUnshift_right]
  have nk : P.vert k≠𝟙 := by
    intro h
    rw [h,turn_one_right] at e
    exact ne (P.vert_injective e.symm)
  have u := (RootParityUnit.vertex P j).mul (P.vertex_sub_one_unit odd k nk)
    (.sub (.vertex k) (.one P (Nat.zero_lt_of_lt j.isLt)))
  rwa [turn_distrib_sub,turn_one_right,e] at u

theorem Polygon.root_sum_unit {n} (P : Polygon n) (odd : n%2=1) (i j : Fin n) (ne : i≠j) :
    RootParityUnit P (P.vert i +ₚ P.vert j) := by
  have ev : RootEven P (scale 2 (P.vert j)) := ⟨_,.vertex j,rfl⟩
  have u := (P.root_diff_unit odd i j ne).add_even ev
  have e : (P.vert i -ₚ P.vert j) +ₚ scale 2 (P.vert j)=P.vert i +ₚ P.vert j := by
    apply point_ext_rc <;> grind [Point.add,Point.sub,scale]
  rwa [e] at u

#print axioms Polygon.root_sum_unit
end A359AllOrder
