import AWGNGeneralPlanarDeletion

namespace AwgnCompletion.PlanarAux
local notation "R" => RatCompletion

/-- Three vectors in the coordinate plane admit a nontrivial scalar relation. -/
theorem planar_three_depend (x y u v s t : R) :
    ∃ a b c : R, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      a*x+b*u+c*s=0 ∧ a*y+b*v+c*t=0 := by
  let A := u*t-v*s
  let B := s*y-t*x
  let C := x*v-y*u
  by_cases H : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0
  · refine ⟨A,B,C,H,?_,?_⟩ <;> dsimp [A,B,C] <;> grind
  have HC : x*v-y*u=0 := by
    change C=0
    by_cases hn : C = 0
    · exact hn
    · exact False.elim (H (Or.inr (Or.inr hn)))
  by_cases hx : x=0
  · by_cases hy : y=0
    · refine ⟨1,0,0,Or.inl ?_,?_,?_⟩ <;> grind
    · refine ⟨v,-y,0,Or.inr (Or.inl ?_),?_,?_⟩ <;> grind
  · refine ⟨u,-x,0,Or.inr (Or.inl ?_),?_,?_⟩ <;> grind

/-- The coefficient sum vanishes as well as both planar coordinate sums. -/
theorem planar_four_affinely_depend (p q r s : Point) :
    ∃ a b c d : R, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) ∧
      a+b+c+d=0 ∧ a*p.x+b*q.x+c*r.x+d*s.x=0 ∧
      a*p.y+b*q.y+c*r.y+d*s.y=0 := by
  obtain ⟨a,b,c,H,X,Y⟩ := planar_three_depend
    (p.x-s.x) (p.y-s.y) (q.x-s.x) (q.y-s.y) (r.x-s.x) (r.y-s.y)
  refine ⟨a,b,c,-(a+b+c),?_,?_,?_,?_⟩
  · rcases H with H|H|H
    · exact Or.inl H
    · exact Or.inr (Or.inl H)
    · exact Or.inr (Or.inr (Or.inl H))
  all_goals grind


/-- A nontrivial affine movement always has a positive and a negative
coordinate, so subtracting it can reach the edge of the simplex. -/
theorem affine_nontrivial_has_both_signs (a b c d : R)
    (H : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0)
    (S : a+b+c+d=0) :
    (0<a ∨ 0<b ∨ 0<c ∨ 0<d) ∧ (a<0 ∨ b<0 ∨ c<0 ∨ d<0) := by
  constructor <;> grind

/-- Subtracting t times a dependence preserves nonnegativity if t is
nonnegative and bounded by every positive-coordinate ratio. -/
theorem simplex_subtract_nonnegative (w h t : R) (hw : 0≤w) (ht : 0≤t)
    (hb : 0<h → t≤w/h) : 0≤w-t*h := by
  by_cases H : 0<h
  · have E := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (hb H)
      (AwgnFieldToolkit.le_of_lt H)
    have F := AwgnFieldToolkit.div_mul_cancel (a:=w) (show h≠0 by grind)
    grind
  · have E := AwgnFieldToolkit.mul_nonneg ht (show 0≤ -h by grind)
    grind

/-- On a minimizing positive coordinate the new weight is zero. -/
theorem simplex_subtract_zero (w h : R) (hh : 0<h) : w-(w/h)*h=0 := by
  have F := AwgnFieldToolkit.div_mul_cancel (a:=w) (show h≠0 by grind)
  grind


/-- A nonempty finite list of ratios has a minimum attained in the list. -/
theorem planar_list_has_minimum (L : List R) (h : L ≠ []) :
    ∃ t∈L, ∀ x∈L,t≤x := by
  induction L with
  | nil => exact False.elim (h rfl)
  | cons a L ih =>
    by_cases H : L=[]
    · subst L
      exact ⟨a,by simp,by simp⟩
    · obtain ⟨b,bm,bl⟩ := ih H
      rcases AwgnFieldToolkit.le_total (a:=a) (b:=b) with ab|ba
      · refine ⟨a,by simp,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with E|E
        · subst x
          exact AwgnFieldToolkit.le_refl
        · exact AwgnFieldToolkit.le_trans ab (bl x E)
      · refine ⟨b,List.mem_cons.mpr (Or.inr bm),?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with E|E
        · subst x
          exact ba
        · exact bl x E


open Classical in
/-- The first boundary hit is attained at some positive movement. Here
entries are (current weight, movement); only positive movements bound t. -/
theorem simplex_first_boundary (L : List (R×R))
    (hw : ∀ e∈L, 0≤e.1) (hpos : ∃ e∈L, 0<e.2) :
    ∃ t : R, 0≤t ∧ (∀ e∈L, 0≤e.1-t*e.2) ∧
      (∃ e∈L, 0<e.2 ∧ e.1-t*e.2=0) := by
  let ratio (e : R×R) : Option R := if 0<e.2 then some (e.1/e.2) else none
  let Q := L.filterMap ratio
  have hin (e : R×R) (he : e∈L) (hp : 0<e.2) : e.1/e.2∈Q := by
    exact List.mem_filterMap.mpr ⟨e,he,by simp [ratio,hp]⟩
  obtain ⟨e,em,ep⟩ := hpos
  have Qne : Q≠[] := by
    intro H
    simpa [H] using hin e em ep
  obtain ⟨t,tm,tmin⟩ := planar_list_has_minimum Q Qne
  obtain ⟨f,fm,F⟩ := List.mem_filterMap.mp tm
  have fp : 0<f.2 := by
    by_cases J : 0<f.2
    · exact J
    · simp [ratio,J] at F
  have T : f.1/f.2=t := by simpa [ratio,fp] using F
  have ht : 0≤t := by
    have P : t*f.2=f.1 := by
      rw [←T]
      exact AwgnFieldToolkit.div_mul_cancel (show f.2≠0 by grind)
    by_cases J : 0≤t
    · exact J
    · exfalso
      have H := AwgnFieldToolkit.mul_pos (show 0< -t by grind) fp
      have K := hw f fm
      grind
  refine ⟨t,ht,?_,⟨f,fm,fp,?_⟩⟩
  · intro g gm
    exact simplex_subtract_nonnegative g.1 g.2 t (hw g gm) ht
      (fun gp=>tmin _ (hin g gm gp))
  · rw [←T]
    exact simplex_subtract_zero f.1 f.2 fp


/-- Eliminate one of four positive weights without changing their total
or either coordinate of their weighted sum. -/
theorem planar_eliminate_four (p q r s : Point) (w x y z : R)
    (hw : 0≤w) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    ∃ W X Y Z : R, (0≤W ∧ 0≤X ∧ 0≤Y ∧ 0≤Z) ∧
      (W=0 ∨ X=0 ∨ Y=0 ∨ Z=0) ∧
      W+X+Y+Z=w+x+y+z ∧
      W*p.x+X*q.x+Y*r.x+Z*s.x=w*p.x+x*q.x+y*r.x+z*s.x ∧
      W*p.y+X*q.y+Y*r.y+Z*s.y=w*p.y+x*q.y+y*r.y+z*s.y := by
  obtain ⟨a,b,c,d,N,S,K,J⟩ := planar_four_affinely_depend p q r s
  let L : List (R×R) := [(w,a),(x,b),(y,c),(z,d)]
  have hL : ∀ e∈L, 0≤e.1 := by
    intro e he
    rcases (show e=(w,a) ∨ e=(x,b) ∨ e=(y,c) ∨ e=(z,d) by simpa [L] using he) with H|H|H|H <;>
      subst e <;> assumption
  have hP : ∃ e∈L, 0<e.2 := by
    rcases (affine_nontrivial_has_both_signs a b c d N S).1 with H|H|H|H
    · exact ⟨(w,a),by simp [L],H⟩
    · exact ⟨(x,b),by simp [L],H⟩
    · exact ⟨(y,c),by simp [L],H⟩
    · exact ⟨(z,d),by simp [L],H⟩
  obtain ⟨t,_,A,e,Em,_,Ez⟩ := simplex_first_boundary L hL hP
  refine ⟨w-t*a,x-t*b,y-t*c,z-t*d,⟨A (w,a) ?_,A (x,b) ?_,A (y,c) ?_,A (z,d) ?_⟩,?_,?_,?_,?_⟩
  all_goals try solve | simp [L]
  · rcases (show e=(w,a) ∨ e=(x,b) ∨ e=(y,c) ∨ e=(z,d) by simpa [L] using Em) with H|H|H|H <;>
      subst e <;> grind
  · have E := congrArg (fun u : R=>t*u) S
    grind
  · have E := congrArg (fun u : R=>t*u) K
    grind
  · have E := congrArg (fun u : R=>t*u) J
    grind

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
