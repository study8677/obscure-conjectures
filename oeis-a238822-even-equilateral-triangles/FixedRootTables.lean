import MonicRemainder
import GenericGram

namespace A401089.FixedRootTables
open Lean.Grind PrimitivePolynomial PolynomialFrobenius RootCharacterSum TreeReduction
open MonicRemainder
attribute [local instance] Ring.intCast Semiring.natCast
variable {A : Type} [CommRing A]

def phi10 : List Int := [1,-1,1,-1]
def phi30 : List Int := [1,1,0,-1,-1,-1,0,1]

def spread : List Int → List Int
  | [] => []
  | a::as => a::0::spread as

theorem spread_length (l : List Int) : (spread l).length=2*l.length := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [spread,ih]; omega

theorem spread_eval (x : A) (l : List Int) :
    evalInt x (spread l)=evalInt (x^2) l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [spread,evalInt_cons,Ring.intCast_zero,ih]
    rw [Semiring.pow_succ,Semiring.pow_one]
    grind

def oddPhi (D : Nat) : List Int := if D=1 then phi10 else phi30
def evenPhi (D : Nat) : List Int := spread (oddPhi D)

theorem eval_phi10 (x : A) :
    evalInt x phi10+x^4=1-x+x^2-x^3+x^4 := by
  simp only [phi10,evalInt_cons,Ring.intCast_one,Ring.intCast_neg,Semiring.pow_succ,
    Semiring.pow_zero,Semiring.one_mul]
  change 1+x*(-1+x*(1+x*(-1+x*0)))+_=_
  grind

theorem eval_phi30 (x : A) :
    evalInt x phi30+x^8=1+x-x^3-x^4-x^5+x^7+x^8 := by
  simp only [phi30,evalInt_cons,Ring.intCast_one,Ring.intCast_neg,Ring.intCast_zero,
    Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
  change 1+x*(1+x*(0+x*(-1+x*(-1+x*(-1+x*(0+x*(1+x*0)))))))+_=_
  grind

theorem phi10_mult (x : A) : (x+1)*(evalInt x phi10+x^4)=x^5+1 := by
  rw [eval_phi10]
  simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
  grind

theorem phi30_mult (x : A) :
    (evalInt x phi30+x^8)*(evalInt x phi10+x^4)=evalInt (x^3) phi10+(x^3)^4 := by
  rw [eval_phi10 x,eval_phi10 (x^3),eval_phi30]
  simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
  grind

theorem half_root_neg (x : A) (m : Nat) (hm : 0<m) (hx : IsExactRoot x (m*2))
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) : x^m=(-1:A) := by
  have h := hx.1
  rw [← pow_power,Semiring.pow_succ,Semiring.pow_one] at h
  have h0 : (x^m-1)*(x^m+1)=0 := by grind
  have h1 : x^m-1≠0 := by
    intro hn
    exact hx.2 m hm (by omega) (by grind)
  obtain h2 := (dom _ _ h0).resolve_left h1
  grind

theorem phi10_zero (x : A) (hx : IsExactRoot x 10)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) : evalInt x phi10+x^4=0 := by
  have hh : x^5=(-1:A) := half_root_neg x 5 (by decide) hx dom
  have h := phi10_mult x
  rw [hh] at h
  have h0 : (x+1)*(evalInt x phi10+x^4)=0 := by grind
  apply (dom _ _ h0).resolve_left
  intro hl
  have he : x=(-1:A) := by grind
  have h2 : x^2=1 := by rw [he,Semiring.pow_succ,Semiring.pow_one]; grind
  exact hx.2 2 (by decide) (by decide) h2

theorem phi30_zero (x : A) (hx : IsExactRoot x 30)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) : evalInt x phi30+x^8=0 := by
  have h10 := root_power_block x 3 10 (by decide) hx
  have h := phi30_mult x
  rw [phi10_zero _ h10 dom] at h
  apply (dom _ _ h).resolve_right
  intro hl
  have hP := phi10_mult x
  rw [hl,Semiring.mul_zero] at hP
  have hNeg : x^5=(-1:A) := by grind
  have hZ : x^10=1 := by
    change x^(5*2)=1
    rw [← pow_power,hNeg,Semiring.pow_succ,Semiring.pow_one]
    grind
  exact hx.2 10 (by decide) (by decide) hZ

theorem odd_phi_zero (x : A) (D : Nat) (hd : D=1 ∨ D=3)
    (hx : IsExactRoot x (10*D))
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    evalInt x (oddPhi D)+x^(oddPhi D).length=0 := by
  rcases hd with rfl | rfl
  · exact phi10_zero x hx dom
  · exact phi30_zero x hx dom

theorem even_phi_zero (x : A) (D : Nat) (hd : D=1 ∨ D=3)
    (hx : IsExactRoot x (20*D))
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    evalInt x (evenPhi D)+x^(evenPhi D).length=0 := by
  have hh : 2*(10*D)=20*D := by omega
  have h := root_power_block x 2 (10*D) (by decide) (hh.symm ▸ hx)
  rw [evenPhi,spread_eval,spread_length,← pow_power]
  exact odd_phi_zero (x^2) D hd h dom


def degreeTable (p : Bool) (D : Nat) : List Int := if p then evenPhi D else oddPhi D
def rootOrder (p : Bool) (D : Nat) : Nat := if p then 20*D else 10*D

def checkedBound (b : Bool) (D : Nat) : Bool :=
  (List.range (rootOrder b D)).all (fun j => (powers (degreeTable b D) j).all (fun c =>
    decide ((-6:Int)≤c ∧ c≤6)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem check_four_bounds :
    checkedBound false 1=true ∧ checkedBound false 3=true ∧
      checkedBound true 1=true ∧ checkedBound true 3=true := by decide +kernel

theorem fixed_coordinates (p : Bool) (D : Nat) (hD : D=1 ∨ D=3) :
    1<rootOrder p D ∧ 0<(degreeTable p D).length ∧
      (degreeTable p D).length=(unitIndices (rootOrder p D)).length ∧
      checkedBound p D=true := by
  rcases hD with rfl | rfl <;> cases p
  · exact ⟨by decide,by decide,by decide,check_four_bounds.1⟩
  · exact ⟨by decide,by decide,by decide,check_four_bounds.2.2.1⟩
  · exact ⟨by decide,by decide,by decide,check_four_bounds.2.1⟩
  · exact ⟨by decide,by decide,by decide,check_four_bounds.2.2.2⟩

theorem fixed_row_bound (p : Bool) (D j : Nat) (hD : D=1 ∨ D=3)
    (hj : j<rootOrder p D) : PentagonRadix.Bounded 6 (powers (degreeTable p D) j) := by
  have h := (fixed_coordinates p D hD).2.2.2
  rw [checkedBound,List.all_eq_true] at h
  have hr := h j (List.mem_range.mpr hj)
  rw [List.all_eq_true] at hr
  intro c hc
  exact of_decide_eq_true (hr c hc)

theorem fixed_polynomial_zero (p : Bool) (D : Nat) (hD : D=1 ∨ D=3) (x : A)
    (hx : IsExactRoot x (rootOrder p D)) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    evalInt x (degreeTable p D)+x^(degreeTable p D).length=0 := by
  cases p
  · exact odd_phi_zero x D hD hx dom
  · exact even_phi_zero x D hD hx dom

def packedPower (p : Bool) (D j : Nat) : Int :=
  PentagonRadix.encode 128 (powers (degreeTable p D) j)

theorem packed_zero_iff_root_sum (p : Bool) (D : Nat) (hD : D=1 ∨ D=3) (x : A)
    (hx : IsExactRoot x (rootOrder p D))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (terms : List Nat) (hlen : terms.length≤10) (hBound : ∀ j∈terms, j<rootOrder p D) :
    (terms.map (packedPower p D)).sum=0 ↔ sumR terms (fun j => x^j)=0 := by
  let phi := degreeTable p D
  let rows := terms.map (powers phi)
  obtain ⟨hN,hPhi,hOrd,_⟩ := fixed_coordinates p D hD
  have hRows : rows.length≤10 := by simpa [rows] using hlen
  have hLen (row : List Int) (hr : row∈rows) : row.length=phi.length := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
    exact powers_length _ hPhi e
  have hB (row : List Int) (hr : row∈rows) : PentagonRadix.Bounded 6 row := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    exact fixed_row_bound _ _ e hD (hBound e he)
  have hChar := sum_powers_zero_iff_vector x (rootOrder p D) hN hx hInt dom phi hPhi
    (Nat.le_of_eq hOrd) (fixed_polynomial_zero p D hD x hx dom) terms
  have hPack := PentagonRadix.encode_sum_zero_iff 128 6 phi.length rows
    (by decide) (by decide) (by omega) hLen hB
  simp only [rows,List.map_map,Function.comp_def] at hPack
  exact hPack.trans hChar.symm


def weight (b : Bool) (D : Nat) : Nat := if b then 8*D else 4*D

def pairedPowers (b : Bool) (D : Nat) (t : Nat×Nat) : List Nat :=
  let m := rootOrder b D
  let a := weight b D*t.1
  [(a+t.2)%m, (a+m-t.2)%m]

def packedPair (b : Bool) (D : Nat) (t : Nat×Nat) : Int :=
  ((pairedPowers b D t).map (packedPower b D)).sum

theorem packedPairs_zero_iff (p : Bool) (D : Nat) (hD : D=1 ∨ D=3) (x : A)
    (hx : IsExactRoot x (rootOrder p D))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (ps : List (Nat×Nat)) (hShort : ps.length≤5) :
    (ps.map (packedPair p D)).sum=0 ↔ sumR (ps.flatMap (pairedPowers p D)) (fun j => x^j)=0 := by
  let m := rootOrder p D
  have hM : 0<m := Nat.lt_trans (by decide) (fixed_coordinates p D hD).1
  have hBounds (j : Nat) (hj : j∈ps.flatMap (pairedPowers p D)) : j<m := by
    obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hj
    simp only [pairedPowers,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl <;> exact Nat.mod_lt _ hM
  have hL (ps : List (Nat×Nat)) : (ps.flatMap (pairedPowers p D)).length=2*ps.length := by
    induction ps with
    | nil => rfl
    | cons t ts ih =>
      simp [pairedPowers,List.flatMap_cons,ih]
      omega
  have hEq (ps : List (Nat×Nat)) : (ps.map (packedPair p D)).sum =
      ((ps.flatMap (pairedPowers p D)).map (packedPower p D)).sum := by
    induction ps with
    | nil => rfl
    | cons t ts ih =>
      simp [List.flatMap_cons,packedPair,ih]
  rw [hEq]
  exact packed_zero_iff_root_sum p D hD x hx hInt dom _ (by rw [hL]; omega) hBounds

end A401089.FixedRootTables
