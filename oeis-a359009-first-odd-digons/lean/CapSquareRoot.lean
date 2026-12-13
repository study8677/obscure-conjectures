import CirclePolynomials

namespace A359009.CapSquareRoot
open Lean.Grind Std A401089 RationalCauchy CirclePolynomials
open OrderedRing Field.IsOrdered

theorem const_lt_of_rat_lt (a b : Rat) (H : a<b) : const a<const b := by
  apply (const_lt_class_iff a (repConst b)).mpr
  exact ⟨b-a,by grind,0,fun _ _=>by change b-a≤b-a; exact Std.le_refl _⟩

theorem const_le_of_rat_le (a b : Rat) (H : a≤b) : const a≤const b :=
  const_le_class_of_pointwise _ (repConst b) (fun _=>H)

theorem const_gap (x : Completion) (H : 0<x) : ∃ a : Rat,0<a∧const a≤x := by
  revert H
  refine Quotient.inductionOn x (fun z H=>?_ )
  change const 0<classOf z at H
  obtain ⟨d,hd,n,Q⟩ := (const_lt_class_iff 0 z).mp H
  refine ⟨d,hd,?_⟩
  change const d≤classOf z
  rw [←shift_eq z n]
  apply const_le_class_of_pointwise
  intro i
  change d≤z.seq (i+n)
  have W := Q (i+n) (by omega)
  grind

noncomputable def signTest (x : Completion) (q : Rat) : Rat := by
  classical
  exact if const (q*q)<x then -1 else 1

theorem sign_lower (x : Completion) (q : Rat) (H : signTest x q≤0) :
    const (q*q)<x := by
  unfold signTest at H
  split at H
  · assumption
  · grind
theorem sign_upper (x : Completion) (q : Rat) (H : 0≤signTest x q) :
    x≤const (q*q) := by
  unfold signTest at H
  split at H <;> grind

theorem const_sub (a b : Rat) : const (a-b)=const a-const b := by
  rw [show a-b=a+-b by grind,const_add,const_neg]
  rfl

theorem sqrt_positive_completion (x : Completion) (hx : 0<x) :
    ∃ y : Completion,0<y ∧ y*y=x := by
  classical
  have upper : ∃ z : Rat,0≤z ∧ x≤const z := by
    refine Quotient.inductionOn x (fun a=>?_)
    obtain ⟨B,B0,HB⟩ := a.bounded
    exact ⟨B,Std.le_of_lt B0,class_le_const_of_pointwise B a (fun j=>(HB j).2)⟩
  obtain ⟨w,w0,W⟩ := upper
  let b : Bracket (signTest x) :=
    ⟨0,w+1,by grind,
      by unfold signTest; have T : const ((0:Rat)*0)<x := by
           rw [Semiring.zero_mul]; exact hx
         rw [ite_eq_left T]
         decide,
      by have P : w≤(w+1)*(w+1) := by
           have T := mul_nonneg w0 w0
           grind
         have D := Std.le_trans W (const_le_of_rat_le _ _ P)
         unfold signTest
         rw [ite_eq_right (show ¬const ((w+1)*(w+1))<x by grind)]
         decide⟩
  let p := leftRep b
  let y := classOf p
  have interval (n : Nat) : const (bisectN b n).lo≤y ∧ y≤const (bisectN b n).hi := by
    unfold y
    rw [←shift_eq p n]
    constructor
    · apply const_le_class_of_pointwise
      intro m
      exact (bisectN_nested b (show n≤m+n by omega)).1
    · apply class_le_const_of_pointwise
      intro m
      have N := (bisectN_nested b (show n≤m+n by omega)).2
      exact Std.le_trans (bisectN b (m+n)).sorted N
  have y0 : 0≤y := by
    have T := (interval 0).1
    change const 0≤y at T
    exact T
  have bounded_both (n : Nat) :
      let a := (bisectN b n).lo
      let d := (bisectN b n).hi
      const (a*a)≤x ∧ x≤const (d*d) ∧ const (a*a)≤y*y ∧ y*y≤const (d*d) := by
    let a := (bisectN b n).lo
    let d := (bisectN b n).hi
    have e : 0≤a := (bisectN_nested b (Nat.zero_le n)).1
    have e' : 0≤const a := const_le_of_rat_le 0 a e
    have lo := Std.le_of_lt (sign_lower x a (bisectN b n).lo_sign)
    have hi := sign_upper x d (bisectN b n).hi_sign
    have J : 0≤const d := Std.le_trans y0 (interval n).2
    have A := Std.le_trans (mul_le_mul_of_nonneg_right (interval n).1 e')
      (mul_le_mul_of_nonneg_left (interval n).1 y0)
    have B := Std.le_trans (mul_le_mul_of_nonneg_right (interval n).2 y0)
      (mul_le_mul_of_nonneg_left (interval n).2 J)
    rw [←const_mul] at A B
    exact ⟨lo,hi,A,B⟩
  have squeeze (δ : Rat) (δ0 : 0<δ) :
      ∃ n : Nat, (bisectN b n).hi*(bisectN b n).hi-(bisectN b n).lo*(bisectN b n).lo<δ := by
    obtain ⟨eps,E,Eh⟩ := shrink (δ/2) (2*(w+1)) (by grind) (by grind)
    obtain ⟨N,HN⟩ := bisectN_width_small b eps E
    refine ⟨N,?_⟩
    let h := (bisectN b N).hi
    let l := (bisectN b N).lo
    have L : l≤h := (bisectN b N).sorted
    have U : h≤w+1 := (bisectN_nested b (Nat.zero_le N)).2
    have D : h-l≤eps := (HN N (Nat.le_refl _)).2
    have g := mul_le_mul_of_nonneg_left (show h+l≤2*(w+1) by grind) (show 0≤h-l by grind)
    have D' := mul_le_mul_of_nonneg_right D (show 0≤2*(w+1) by grind)
    change h*h-l*l<δ
    grind
  have Eq : y*y=x := by
    by_cases B : x<y*y
    · obtain ⟨δ,δ0,Q⟩ := const_gap (y*y-x) (by grind)
      obtain ⟨n,E⟩ := squeeze δ δ0
      obtain ⟨L,U,V,T⟩ := bounded_both n
      have F := const_lt_of_rat_lt _ _ E
      rw [const_sub] at F
      grind
    · by_cases D : y*y<x
      · obtain ⟨δ,δ0,Q⟩ := const_gap (x-y*y) (by grind)
        obtain ⟨n,E⟩ := squeeze δ δ0
        obtain ⟨L,U,V,T⟩ := bounded_both n
        have F := const_lt_of_rat_lt _ _ E
        rw [const_sub] at F
        grind
      · grind
  refine ⟨y,?_,Eq⟩
  by_cases K : 0<y
  · exact K
  · have T : y=0 := by grind
    rw [T,Semiring.zero_mul] at Eq
    grind

end A359009.CapSquareRoot
