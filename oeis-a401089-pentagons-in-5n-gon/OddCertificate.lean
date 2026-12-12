import Std

namespace PentagonOdd
/-- Little-endian signed-radix evaluation of remainders in Z[X]/Phi. -/
def encode (row : List Int) : Int := row.foldr (fun a b => a + 128*b) 0

def poly10 : List Int := [1,-1,1,-1]
def poly30 : List Int := [1,1,0,-1,-1,-1,0,1]

def step (phi r : List Int) : List Int :=
  (0 :: r.take (phi.length-1)).zipWith (fun a b => a-r.getLast!*b) phi
def start (phi : List Int) : List Int := 1 :: List.replicate (phi.length-1) 0
def power (phi : List Int) (i : Nat) : List Int :=
  Nat.rec (start phi) (fun _ r => step phi r) i

def order (D : Nat) : Nat := 10*D
def phi (D : Nat) := if D==1 then poly10 else poly30
def packed (D : Nat) (k u : Nat) : Int :=
  encode (power (phi D) ((4*D*k+u)%order D)) +
  encode (power (phi D) ((4*D*k+order D-u)%order D))

def domain (D parity : Nat) : List Nat :=
  ((List.range (5*D-1)).map (·+1)).filter fun u => u%2==parity
def tab1 : Array (Array Int) := #[
  #[2, -2080767, -2080768, 2080768, 2080767],
  #[4161790, 2097151, 16256, -16256, -2097151],
  #[-4194304, -2097279, -127, 127, 2097279],
  #[32768, 2097280, 2080896, -2080896, -2097280],
  #[-256, -16385, -16257, 16257, 16385]
]
def tab3 : Array (Array Int) := #[
  #[2, -567347729383297, 562915325264001, -562949951307776, -4397778075520, 1, -562949951307777, 1125865276571777, -1125865276571777, 562949951307777, -1, 4397778075520, 562949951307776, -562915325264001, 567347729383297],
  #[1125899906809856, -558517278736641, 567382089121792, 567347997818880, -562915323150593, 562949953404928, 4398044413952, 34091302912, -34091302912, -4398044413952, -562949953404928, 562915323150593, -567347997818880, -567382089121792, 558517278736641],
  #[-1134695995637762, 562880963412098, -567347999932288, -567347999916032, 562880965509249, -567347997818881, -2097151, -16256, 16256, 2097151, 567347997818881, -562880965509249, 567347999916032, 567347999932288, -562880963412098],
  #[8796093022208, 562984313159680, -562915054715009, 567347999916033, 34359754751, 4398046511104, 562949953404929, -1130263054631042, 1130263054631042, -562949953404929, -4398046511104, -34359754751, -567347999916033, 562915054715009, -562984313159680],
  #[-4194304, -268451840, -34359738496, -4398046511105, 4397775962113, -2097152, -4398044413953, 4363686772609, -4363686772609, 4398044413953, 2097152, -4397775962113, 4398046511105, 34359738496, 268451840]
]

def tab (D : Nat) := if D==1 then tab1 else tab3
def v (D k u : Nat) : Int := ((tab D)[k]!)[u]!
def bad (D a b c d e : Nat) : Bool :=
  (v D 0 a + v D 1 b + v D 2 c + v D 3 d + v D 4 e == 0) &&
  !(a==b && a==c && a==d && a==e) &&
  (v D 0 a + v D 0 b + v D 0 c + v D 0 d + v D 0 e != 0)

def checkRow (D p a : Nat) : Bool :=
  let s := domain D p
  s.all fun b => s.all fun c => s.all fun d => s.all fun e => !(bad D a b c d e)

theorem checkedTables :
    (∀ (k : Fin 5) (u : Fin 5), v 1 k.val u.val = packed 1 k.val u.val) ∧
    (∀ (k : Fin 5) (u : Fin 15), v 3 k.val u.val = packed 3 k.val u.val) := by decide

theorem checkedPeriod :
    power poly10 10 = start poly10 ∧ power poly30 30 = start poly30 := by decide

theorem checkedBound :
    (∀ (i : Fin 10) (j : Fin 4), let r:=power poly10 i.val
      r.length=4 ∧ -1 ≤ r[j.val]! ∧ r[j.val]! ≤ 1) ∧
    (∀ (i : Fin 30) (j : Fin 8), let r:=power poly30 i.val
      r.length=8 ∧ -1 ≤ r[j.val]! ∧ r[j.val]! ≤ 1) := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem row1_2 : checkRow 1 0 2 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem row1_4 : checkRow 1 0 4 = true := by decide
theorem all1_0 : ((domain 1 0).all (checkRow 1 0)) = true := by
  simp [domain, List.range_succ, row1_2, row1_4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem row1_1 : checkRow 1 1 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem row1_3 : checkRow 1 1 3 = true := by decide
theorem all1_1 : ((domain 1 1).all (checkRow 1 1)) = true := by
  simp [domain, List.range_succ, row1_1, row1_3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem row3_2 : checkRow 3 0 2 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem row3_4 : checkRow 3 0 4 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem row3_6 : checkRow 3 0 6 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem row3_8 : checkRow 3 0 8 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem row3_10 : checkRow 3 0 10 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem row3_12 : checkRow 3 0 12 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem row3_14 : checkRow 3 0 14 = true := by decide
theorem all3_0 : ((domain 3 0).all (checkRow 3 0)) = true := by
  simp [domain, List.range_succ, row3_2, row3_4, row3_6, row3_8, row3_10, row3_12, row3_14]
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem row3_1 : checkRow 3 1 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem row3_3 : checkRow 3 1 3 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem row3_5 : checkRow 3 1 5 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem row3_7 : checkRow 3 1 7 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem row3_9 : checkRow 3 1 9 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem row3_11 : checkRow 3 1 11 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem row3_13 : checkRow 3 1 13 = true := by decide
theorem all3_1 : ((domain 3 1).all (checkRow 3 1)) = true := by
  simp [domain, List.range_succ, row3_1, row3_3, row3_5, row3_7, row3_9, row3_11, row3_13]

theorem inDomain (D p u : Nat) :
    u ∈ domain D p ↔ 0 < u ∧ u < 5*D ∧ u%2=p := by
  simp only [domain, List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hp⟩
    omega
  · rintro ⟨hu, hb, hp⟩
    exact ⟨⟨u-1, by omega, by omega⟩, hp⟩

theorem allRows (D p : Nat) (hD : D = 1 ∨ D = 3) (hp : p < 2) :
    ((domain D p).all (checkRow D p)) = true := by
  have hP : p=0 ∨ p=1 := by omega
  rcases hD with rfl | rfl <;> rcases hP with rfl | rfl
  exact all1_0
  exact all1_1
  exact all3_0
  exact all3_1

theorem lookup_exact (D k u : Nat) (hD : D=1 ∨ D=3) (hk : k<5) (hu : u<5*D) :
    v D k u = packed D k u := by
  rcases hD with rfl | rfl
  · exact checkedTables.1 ⟨k,hk⟩ ⟨u,hu⟩
  · exact checkedTables.2 ⟨k,hk⟩ ⟨u,hu⟩

theorem odd_zero_fourier (D p a b c d e : Nat)
    (hD : D=1 ∨ D=3) (hp : p<2)
    (ha : a ∈ domain D p) (hb : b ∈ domain D p)
    (hc : c ∈ domain D p) (hd : d ∈ domain D p) (he : e ∈ domain D p)
    (hz : packed D 0 a + packed D 1 b + packed D 2 c + packed D 3 d + packed D 4 e = 0) :
    (a=b ∧ a=c ∧ a=d ∧ a=e) ∨
    packed D 0 a + packed D 0 b + packed D 0 c + packed D 0 d + packed D 0 e = 0 := by
  have ht : ∀ u ∈ domain D p, ∀ k, k<5 → v D k u = packed D k u := by
    intro u hu k hk
    exact lookup_exact D k u hD hk ((inDomain D p u).mp hu).2.1
  have h0 := List.all_eq_true.mp (allRows D p hD hp) a ha
  unfold checkRow at h0
  have h1 := List.all_eq_true.mp h0 b hb
  have h2 := List.all_eq_true.mp h1 c hc
  have h3 := List.all_eq_true.mp h2 d hd
  have h4 := List.all_eq_true.mp h3 e he
  simp only [bad, ht a ha 0 (by decide), ht b hb 1 (by decide),
    ht c hc 2 (by decide), ht d hd 3 (by decide), ht e he 4 (by decide),
    ht b hb 0 (by decide), ht c hc 0 (by decide), ht d hd 0 (by decide),
    ht e he 0 (by decide), hz, Bool.not_eq_true'] at h4
  by_cases h : a=b ∧ a=c ∧ a=d ∧ a=e
  · exact Or.inl h
  · right
    by_cases hm : packed D 0 a + packed D 0 b + packed D 0 c + packed D 0 d + packed D 0 e = 0
    · exact hm
    · rcases Decidable.not_and_iff_not_or_not.mp h with h' | h'
      · simp [h', hm] at h4
      · rcases Decidable.not_and_iff_not_or_not.mp h' with h' | h'
        · simp [h', hm] at h4
        · rcases Decidable.not_and_iff_not_or_not.mp h' with h' | h'
          · simp [h', hm] at h4
          · simp [h', hm] at h4

end PentagonOdd
