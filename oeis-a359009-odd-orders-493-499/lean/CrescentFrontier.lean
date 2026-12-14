import CrescentComponent

namespace A359Topology
open AwgnCompletion Lean.Grind
open IntCap (Point zsq_nonneg square_mono_nonneg)
local notation "R" => RatCompletion

def SeqClosure (S : Point R → Prop) (p : Point R) : Prop :=
  ∃ q : Nat → Point R, (∀ n, S (q n)) ∧
    RealConverges (fun n => (q n).x) p.x ∧ RealConverges (fun n => (q n).y) p.y

noncomputable def approach (n : Nat) : R := ofRat (AwgnBisection.dyadicWidth 1 (n+1))

theorem approach_bounds (n : Nat) : 0<approach n ∧ approach n<1 := by
  have h := dyadic_positive (n+1)
  have H := dyadic_mono (show 1≤n+1 by omega)
  have u : AwgnBisection.dyadicWidth 1 1 < 1 := by change (1:Rat)/2<1;grind
  exact ⟨(rat_lt_iff 0 _).mpr h,(rat_lt_iff _ 1).mpr (by grind)⟩

theorem approach_limit : RealConverges approach 0 := by
  intro e he
  obtain ⟨r, r0, re⟩ := embedded_positive_lower_bound e he
  obtain ⟨N,hN⟩ := dyadic_tail r r0
  refine ⟨N,?_⟩
  intro n hn
  have h := hN (n+1) (by omega)
  have h' : approach n < ofRat r := (rat_lt_iff _ _).mpr h
  have hp := (approach_bounds n).1
  grind

theorem weak_of_limit (c : CapData) (p : Point R) (h : SeqClosure c.inside p) :
    c.insideClosed p := by
  obtain ⟨q,inQ,x,y⟩ := h
  have X2 := limit_mul _ _ _ _ x x
  have Y2 := limit_mul _ _ _ _ y y
  have A := limit_add _ _ _ _ X2 Y2
  have dx := limit_sub _ _ _ _ x (limit_const c.d)
  have BX := limit_mul _ _ _ _ dx dx
  have B := limit_add _ _ _ _ BX Y2
  exact ⟨limit_preserves_le _ _ _ _ A (limit_const _) ⟨0,fun n _=>by have := (inQ n).1;grind⟩,
    limit_preserves_le _ _ _ _ (limit_const _) B ⟨0,fun n _=>by have := (inQ n).2;grind⟩⟩

noncomputable def frac (L U X : R) : R := by
  classical
  exact if L<U then (X-L)/(U-L) else 1/2

theorem frac_spec (L U X : R) (hL : L≤X) (hU : X≤U) :
    0≤frac L U X ∧ frac L U X≤1 ∧ lerp L U (frac L U X)=X := by
  classical
  unfold frac
  by_cases h : L<U
  · rw [ite_eq_left h]
    have e := Lean.Grind.Field.div_mul_cancel
      (x:=X-L) (y:=U-L) (by grind : U-L≠0)
    constructor
    · by_cases q : 0≤(X-L)/(U-L)
      · exact q
      · have z := AwgnFieldToolkit.mul_pos (show 0 < -((X-L)/(U-L)) by grind)
          (show 0<U-L by grind)
        grind
    · constructor
      · by_cases q : (X-L)/(U-L)≤1
        · exact q
        · have z := AwgnFieldToolkit.mul_pos (show 0<(X-L)/(U-L)-1 by grind)
            (show 0<U-L by grind)
          grind
      · unfold lerp;grind
  · rw [ite_eq_right h]
    unfold lerp
    grind

theorem weak_in_closure (c : CapData) (hc : Admissible c)
    (p : Point R) (h : c.insideClosed p) : SeqClosure c.inside p := by
  obtain ⟨hy,hL,hU⟩ := (weak_slice c hc p.x p.y).mp h
  let t := frac (c.left p.y) (c.right p.y) p.x
  have Ht := frac_spec (c.left p.y) (c.right p.y) p.x hL hU
  let y := fun n => (1-approach n)*p.y
  let s := fun n => (1-approach n)*t+approach n*(1/2:R)
  let x := fun n => lerp (c.left (y n)) (c.right (y n)) (s n)
  let q := fun n => (⟨x n,y n⟩ : Point R)
  have ap := approach_limit
  have minus := limit_sub _ _ _ _ (limit_const (1:R)) ap
  have yL : RealConverges y p.y := by
    have Q := limit_mul _ _ _ _ minus (limit_const p.y)
    have E : ((1:R)-0)*p.y=p.y := by grind
    rwa [E] at Q
  have sL : RealConverges s t := by
    have Q := limit_add _ _ _ _ (limit_mul _ _ _ _ minus (limit_const t))
      (limit_mul _ _ _ _ ap (limit_const (1/2:R)))
    have E : ((1:R)-0)*t+0*(1/2:R)=t := by grind
    rwa [E] at Q
  have lx := c.left_cont y p.y yL
  have rx := c.right_cont y p.y yL
  have letL := limit_add _ _ _ _ lx (limit_mul _ _ _ _ sL (limit_sub _ _ _ _ rx lx))
  have xL : RealConverges x p.x := by
    change RealConverges x (lerp (c.left p.y) (c.right p.y) t) at letL
    rw [Ht.2.2] at letL
    exact letL
  refine ⟨q,?_,xL,yL⟩
  intro n
  have a := (approach_bounds n).1
  have b := (approach_bounds n).2
  have hpos := hc.hpos
  have factor : 0<1-approach n := by grind
  have facLt : (1-approach n)*(1-approach n)<1 := by
    have h' := square_lt_nonneg (show 0≤1-approach n by grind)
      (show (1-approach n)<1 by grind)
    grind
  have yy : y n*y n<c.h2 := by
    by_cases hz : p.y=0
    · dsimp [y];rw [hz];grind
    · have hp : 0<p.y*p.y := by
        have q := zsq_nonneg p.y
        by_cases h : 0<p.y
        · exact AwgnFieldToolkit.mul_pos h h
        · have q := AwgnFieldToolkit.mul_pos (show 0< -p.y by grind) (show 0< -p.y by grind)
          grind
      have h := AwgnFieldToolkit.mul_pos
        (show 0<1-(1-approach n)*(1-approach n) by grind) hp
      dsimp [y];grind
  have hst : 0<s n ∧ s n<1 := by
    have h := AwgnFieldToolkit.mul_pos a (show (0:R)<1-(1/2:R) by grind)
    have q := AwgnFieldToolkit.mul_pos a (show (0:R)<1/2 by grind)
    have h' := AwgnFieldToolkit.mul_nonneg (show 0≤1-approach n by grind) Ht.1
    have q' := AwgnFieldToolkit.mul_nonneg (show 0≤1-approach n by grind) (show 0≤1-t by have := Ht.2.1;grind)
    dsimp [s]; grind
  have hu := slice_strict_nonempty c hc (y n) yy
  have e1 := AwgnFieldToolkit.mul_pos hst.1 (show 0<c.right (y n)-c.left (y n) by grind)
  have e2 := AwgnFieldToolkit.mul_pos (show 0<1-s n by have := hst.2;grind)
    (show 0<c.right (y n)-c.left (y n) by grind)
  apply (strict_slice c hc (x n) (y n)).mpr
  dsimp [x,lerp]
  exact ⟨yy,by grind,by grind⟩

theorem crescent_closure (c : CapData) (hc : Admissible c) (p : Point R) :
    SeqClosure c.inside p ↔ c.insideClosed p :=
  ⟨weak_of_limit c p,weak_in_closure c hc p⟩

#print axioms crescent_closure
end A359Topology
