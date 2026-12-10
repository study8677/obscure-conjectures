import AWGNPlanarAffineDependence

namespace AwgnCompletion.PlanarAux
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_nonneg mul_pos mul_le_mul_of_nonneg_right div_mul_cancel)

/-- Unnormalized positive dependence; repeated points are allowed, and
the coefficient sum must be strictly positive. -/
def PositivePlanarDependence (p q r : Point) : Prop :=
  ∃ a b c : R, 0≤a ∧ 0≤b ∧ 0≤c ∧ 0<a+b+c ∧
    a*p.x+b*q.x+c*r.x=0 ∧ a*p.y+b*q.y+c*r.y=0

theorem planar_crossing_gives_dependence (p u v : Point)
    (hp : 0<p.x) (hy : p.y=0) (hu : 0<u.y) (hv : v.y<0)
    (H : u.x*(-v.y)+v.x*u.y≤0) : PositivePlanarDependence p u v := by
  let a := -(u.x*(-v.y)+v.x*u.y)
  let b := p.x*(-v.y)
  let c := p.x*u.y
  have B : 0<b := mul_pos hp (by grind)
  have C : 0<c := mul_pos hp hu
  refine ⟨a,b,c,?_,?_,?_,?_,?_,?_⟩
  all_goals dsimp [a,b,c] at * <;> grind

theorem planar_axis_negative_gives_dependence (p v : Point)
    (hp : 0<p.x) (hy : p.y=0) (vx : v.x≤0) (vy : v.y=0) :
    PositivePlanarDependence p v v := by
  refine ⟨-v.x,p.x,0,?_,?_,?_,?_,?_,?_⟩ <;> grind

/-- Multiplying an inequality by a strictly positive scalar reflects it. -/
theorem planar_le_of_pos_mul_right {a b c : R} (hc : 0<c)
    (H : a*c≤b*c) : a≤b := by
  by_cases L : a≤b
  · exact L
  · have Z := mul_pos (show 0<a-b by grind) hc
    grind

theorem planar_upper_ratio (u v : Point) (hu : 0<u.y) (hv : v.y<0)
    (H : 0≤u.x*(-v.y)+v.x*u.y) : -u.x/u.y≤v.x/(-v.y) := by
  have U := div_mul_cancel (a:=-u.x) (show u.y≠0 by grind)
  have V := div_mul_cancel (a:=v.x) (show -v.y≠0 by grind)
  apply planar_le_of_pos_mul_right (c:=u.y*(-v.y)) (mul_pos hu (by grind))
  have H₁ := congrArg (fun x : R=>x*(-v.y)) U
  have H₂ := congrArg (fun x : R=>x*u.y) V
  grind

theorem planar_nonnegative_of_ratio_bounds (u : Point) (t : R)
    (Z : u.y=0 → 0≤u.x) (L : 0<u.y → -u.x/u.y≤t)
    (U : u.y<0 → t≤u.x/(-u.y)) : 0≤u.x+t*u.y := by
  by_cases P : 0<u.y
  · have E := div_mul_cancel (a:=-u.x) (show u.y≠0 by grind)
    have H := mul_le_mul_of_nonneg_right (L P) (show 0≤u.y by grind)
    grind
  · by_cases N : u.y<0
    · have E := div_mul_cancel (a:=u.x) (show -u.y≠0 by grind)
      have H := mul_le_mul_of_nonneg_right (U N) (show 0≤-u.y by grind)
      grind
    · have Y : u.y=0 := by grind
      simpa [Y,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using Z Y


open Classical in
/-- Exhaustive planar separation, in coordinates where the anchor is on
the positive horizontal axis. The certificate uses actual list points. -/
theorem planar_finite_axis_dichotomy {α : Type} (z : α→Point) (L : List α) (a : α)
    (hp : 0<(z a).x) (hy : (z a).y=0) :
    (∃ t : R, ∀ i∈L, 0≤(z i).x+t*(z i).y) ∨
      (∃ i∈L, ∃ j∈L, PositivePlanarDependence (z a) (z i) (z j)) := by
  by_cases Hdep : ∃ i∈L, ∃ j∈L, PositivePlanarDependence (z a) (z i) (z j)
  · exact Or.inr Hdep
  left
  have Z (i : α) (im : i∈L) (iy : (z i).y=0) : 0≤(z i).x := by
    by_cases H : 0≤(z i).x
    · exact H
    · exact False.elim (Hdep ⟨i,im,i,im,planar_axis_negative_gives_dependence
        (z a) (z i) hp hy (by grind) iy⟩)
  have cross (i j : α) (im : i∈L) (jm : j∈L) (ip : 0<(z i).y) (jn : (z j).y<0) :
      -(z i).x/(z i).y≤(z j).x/(-(z j).y) := by
    apply planar_upper_ratio (z i) (z j) ip jn
    by_cases H : 0≤(z i).x*(-(z j).y)+(z j).x*(z i).y
    · exact H
    · exact False.elim (Hdep ⟨i,im,j,jm,planar_crossing_gives_dependence
        (z a) (z i) (z j) hp hy ip jn (by grind)⟩)
  let lo (i : α) : Option R := if 0<(z i).y then some ((z i).x/(z i).y) else none
  let hi (i : α) : Option R := if (z i).y<0 then some ((z i).x/(-(z i).y)) else none
  let Qlo := L.filterMap lo
  let Qhi := L.filterMap hi
  have ml (i : α) (im : i∈L) (p : 0<(z i).y) : (z i).x/(z i).y∈Qlo :=
    List.mem_filterMap.mpr ⟨i,im,by simp [lo,p]⟩
  have mh (i : α) (im : i∈L) (p : (z i).y<0) : (z i).x/(-(z i).y)∈Qhi :=
    List.mem_filterMap.mpr ⟨i,im,by simp [hi,p]⟩
  have neg_div (i : α) (p : 0<(z i).y) : -(z i).x/(z i).y=-((z i).x/(z i).y) := by
    have A := div_mul_cancel (a:=-(z i).x) (show (z i).y≠0 by grind)
    have B := div_mul_cancel (a:=(z i).x) (show (z i).y≠0 by grind)
    have C := planar_le_of_pos_mul_right p (show (-(z i).x/(z i).y)*(z i).y≤
      (-((z i).x/(z i).y))*(z i).y by grind)
    have D := planar_le_of_pos_mul_right p (show (-((z i).x/(z i).y))*(z i).y≤
      (-(z i).x/(z i).y)*(z i).y by grind)
    exact AwgnFieldToolkit.le_antisymm C D
  by_cases N : Qlo=[]
  · by_cases M : Qhi=[]
    · refine ⟨0,?_⟩
      intro i im
      apply planar_nonnegative_of_ratio_bounds _ _ (Z i im)
      · intro p
        have X := ml i im p
        rw [N] at X
        exact False.elim (List.not_mem_nil X)
      · intro p
        have X := mh i im p
        rw [M] at X
        exact False.elim (List.not_mem_nil X)
    · obtain ⟨t,_,tmin⟩ := planar_list_has_minimum Qhi M
      refine ⟨t,?_⟩
      intro i im
      apply planar_nonnegative_of_ratio_bounds _ _ (Z i im)
      · intro p
        have X := ml i im p
        rw [N] at X
        exact False.elim (List.not_mem_nil X)
      · intro p
        exact tmin _ (mh i im p)
  · obtain ⟨t,tm,tmin⟩ := planar_list_has_minimum Qlo N
    obtain ⟨j,jm,J⟩ := List.mem_filterMap.mp tm
    have jp : 0<(z j).y := by
      by_cases E : 0<(z j).y
      · exact E
      · simp [lo,E] at J
    have jt : (z j).x/(z j).y=t := by simpa [lo,jp] using J
    refine ⟨-t,?_⟩
    intro i im
    apply planar_nonnegative_of_ratio_bounds _ _ (Z i im)
    · intro p
      have X := tmin _ (ml i im p)
      rw [neg_div i p]
      grind
    · intro p
      have X := cross j i jm im jp p
      rw [neg_div j jp,jt] at X
      exact X


def planarAnchor (v q : Point) : Point := ⟨score v q,perp v q⟩

theorem planar_positive_anchor_norm (v : Point) (H : v.x≠0 ∨ v.y≠0) :
    0<score v v := by
  have X := square_nonnegative v.x
  have Y := square_nonnegative v.y
  unfold score
  rcases H with H|H
  · by_cases P : 0<v.x
    · have Q := mul_pos P P
      grind
    · have A : 0< -v.x := by grind
      have Q := mul_pos A A
      grind
  · by_cases P : 0<v.y
    · have Q := mul_pos P P
      grind
    · have A : 0< -v.y := by grind
      have Q := mul_pos A A
      grind

theorem planar_anchor_dependence_pullback (v p q r : Point) (hv : 0<score v v)
    (H : PositivePlanarDependence (planarAnchor v p) (planarAnchor v q) (planarAnchor v r)) :
    PositivePlanarDependence p q r := by
  obtain ⟨a,b,c,A,B,C,P,X,Y⟩ := H
  let U := a*p.x+b*q.x+c*r.x
  let V := a*p.y+b*q.y+c*r.y
  have E : v.x*U+v.y*V=0 := by dsimp [U,V,planarAnchor,score] at *; grind
  have F : v.x*V-v.y*U=0 := by dsimp [U,V,planarAnchor,perp] at *; grind
  have Hx : U*score v v=0 := by
    have G := congrArg (fun s : R=>v.x*s) E
    have I := congrArg (fun s : R=>v.y*s) F
    unfold score
    grind
  have Hy : V*score v v=0 := by
    have G := congrArg (fun s : R=>v.y*s) E
    have I := congrArg (fun s : R=>v.x*s) F
    unfold score
    grind
  have zero_of (w : R) (h : w*score v v=0) : w=0 := by
    apply AwgnFieldToolkit.le_antisymm
    · apply planar_le_of_pos_mul_right hv
      grind
    · apply planar_le_of_pos_mul_right hv
      grind
  exact ⟨a,b,c,A,B,C,P,zero_of U Hx,zero_of V Hy⟩

/-- All anchored finite lists admit a nonzero closed-half-plane
normal or a positive dependence supported on at most three indices. -/
theorem planar_finite_dichotomy {α : Type} (z : α→Point) (L : List α) (a : α) (am : a∈L) :
    (∃ v : Point, 0<score v v ∧ ∀ i∈L, 0≤score v (z i)) ∨
      (∃ i∈L, ∃ j∈L, PositivePlanarDependence (z a) (z i) (z j)) := by
  let v := z a
  by_cases H : v.x≠0 ∨ v.y≠0
  · have hp := planar_positive_anchor_norm v H
    have hy : (planarAnchor v (z a)).y=0 := by dsimp [planarAnchor,perp,v]; grind
    obtain E|E := planar_finite_axis_dichotomy (fun i=>planarAnchor v (z i)) L a hp hy
    · obtain ⟨t,T⟩ := E
      let w : Point := ⟨v.x-t*v.y,v.y+t*v.x⟩
      left
      have W : score w v=score v v := by dsimp [w,score]; grind
      have N : w.x≠0 ∨ w.y≠0 := by
        by_cases N : w.x≠0
        · exact Or.inl N
        · by_cases M : w.y≠0
          · exact Or.inr M
          · have X : w.x=0 := by grind
            have Y : w.y=0 := by grind
            have Z : score w v=0 := by unfold score; rw [X,Y]; grind
            rw [W] at Z
            grind
      refine ⟨w,planar_positive_anchor_norm w N,?_⟩
      intro i im
      have Q := T i im
      dsimp [planarAnchor,score,perp] at Q
      dsimp [w,score]
      grind
    · obtain ⟨i,im,j,jm,E⟩ := E
      exact Or.inr ⟨i,im,j,jm,planar_anchor_dependence_pullback v _ _ _ hp E⟩
  · right
    have X : v.x=0 := by
      by_cases J : v.x=0
      · exact J
      · exact False.elim (H (Or.inl J))
    have Y : v.y=0 := by
      by_cases J : v.y=0
      · exact J
      · exact False.elim (H (Or.inr J))
    refine ⟨a,am,a,am,1,0,0,?_,?_,?_,?_,?_,?_⟩ <;> dsimp [v] at X Y <;> grind

end AwgnCompletion.PlanarAux
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
