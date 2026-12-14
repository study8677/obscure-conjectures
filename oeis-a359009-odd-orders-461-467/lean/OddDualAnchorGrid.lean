import RootIntegerBezoutCertificate
namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion
local notation "R" => RatCompletion
local infixl:70 " *ₚ " => turn
local infixl:65 " +ₚ " => Point.add
local infixl:65 " -ₚ " => Point.sub
local notation "𝟘" => (⟨0,0⟩ : Point R)
local notation "𝟙" => (Point.one : Point R)

noncomputable def diameterGridFoot (a b e : Point R) : Point R :=
  (a +ₚ b) -ₚ ((conj (a -ₚ b)) *ₚ (b *ₚ e))

theorem diameterGridFoot_first_carrier (a b e : Point R)
    (bu : b.normSq=1) (eu : e.normSq=1) (ab : a≠b) :
    (diameterCarrier a b ab).has (diameterGridFoot a b e) := by
  change ((diameterGridFoot a b e) -ₚ (a +ₚ b)).normSq-(a -ₚ b).normSq=0
  have eq : diameterGridFoot a b e -ₚ (a +ₚ b)=opposite ((conj (a -ₚ b)) *ₚ (b *ₚ e)) := by
    apply point_ext_rc <;> grind only [diameterGridFoot,Point.add,Point.sub,opposite]
  rw [eq]
  have ho (x : Point R) : (opposite x).normSq=x.normSq := by grind only [opposite,Point.normSq]
  have u : (b *ₚ e).normSq=1 := by rw [norm_turn_unit _ _ bu,eu]
  rw [ho,rootTurn_comm (conj _),norm_turn_unit _ _ u,conj_norm]
  grind only

theorem diameterGridFoot_second_displacement (a b e : Point R)
    (au : a.normSq=1) (bu : b.normSq=1) :
    diameterGridFoot a b e -ₚ (a +ₚ e)=(b *ₚ conj a) *ₚ (a -ₚ e) := by
  apply point_ext_rc
  · change a.x+b.x-((a.x-b.x)*(b.x*e.x-b.y*e.y)-(-(a.y-b.y))*(b.x*e.y+b.y*e.x))-(a.x+e.x)=_
    simp only [turn,Point.cmul,conj,Point.sub]
    have aeq := congrArg (fun t : R => b.x*t) au
    have beqx := congrArg (fun t : R => e.x*t) bu
    grind only [Point.normSq]
  · change a.y+b.y-((a.x-b.x)*(b.x*e.y+b.y*e.x)+(-(a.y-b.y))*(b.x*e.x-b.y*e.y))-(a.y+e.y)=_
    simp only [turn,Point.cmul,conj,Point.sub]
    have aeq := congrArg (fun t : R => b.y*t) au
    have beqy := congrArg (fun t : R => e.y*t) bu
    grind only [Point.normSq]

theorem diameterGridFoot_second_carrier (a b e : Point R)
    (au : a.normSq=1) (bu : b.normSq=1) (ae : a≠e) :
    (diameterCarrier a e ae).has (diameterGridFoot a b e) := by
  change (diameterGridFoot a b e -ₚ (a +ₚ e)).normSq-(a -ₚ e).normSq=0
  rw [diameterGridFoot_second_displacement _ _ _ au bu]
  have hu : (b *ₚ conj a).normSq=1 := by rw [norm_turn_unit _ _ bu,conj_norm,au]
  rw [norm_turn_unit _ _ hu]
  grind only

theorem diameterGridFoot_at_anchor (a b : Point R) (au : a.normSq=1) (bu : b.normSq=1) :
    diameterGridFoot a b a=scale 2 a := by
  have d := diameterGridFoot_second_displacement a b a au bu
  have zero : a -ₚ a=𝟘 := by apply point_ext_rc <;> grind only [Point.sub]
  rw [zero] at d
  have q : (b *ₚ conj a) *ₚ 𝟘=𝟘 := by
    apply point_ext_rc <;> grind only [turn,Point.cmul]
  rw [q] at d
  apply point_ext_rc
  · have h := congrArg Point.x d
    grind only [scale,Point.sub,Point.add]
  · have h := congrArg Point.y d
    grind only [scale,Point.sub,Point.add]

theorem Polygon.chords_at_same_anchor_inj {n : Nat} (P : Polygon n)
    (a b c : Fin n) (ab : a≠b) (ac : a≠c) (h : P.chord a b ab=P.chord a c ac) : b=c := by
  have e := congrArg Carrier.center h
  change P.vert a +ₚ P.vert b=P.vert a +ₚ P.vert c at e
  apply P.vert_injective
  apply point_ext_rc
  · have h := congrArg Point.x e
    grind only [Point.add]
  · have h := congrArg Point.y e
    grind only [Point.add]

noncomputable def Polygon.gridFoot {n} (P : Polygon n) (a b e : Fin n) : Point R :=
  diameterGridFoot (P.vert a) (P.vert b) (P.vert e)

theorem Polygon.gridFoot_vertex {n} (P : Polygon n) (a b e : Fin n)
    (ab : a≠b) (eb : e≠b) :
    (P.chord a b ab).has (P.gridFoot a b e) ∧
      ¬regular P.carriers P.marks (P.gridFoot a b e) := by
  have on := diameterGridFoot_first_carrier (P.vert a) (P.vert b) (P.vert e)
    (P.vert_unit b) (P.vert_unit e) (fun h=>ab (P.vert_injective h))
  refine ⟨on,?_⟩
  by_cases ae : a=e
  · subst e
    have h : P.gridFoot a b a=P.corner a := diameterGridFoot_at_anchor _ _ (P.vert_unit a) (P.vert_unit b)
    intro reg
    exact reg.1 (h.symm ▸ (List.mem_ofFn.mpr ⟨a,rfl⟩ : P.corner a∈P.marks))
  · have h₂ : (P.chord a e ae).has (P.gridFoot a b e) := diameterGridFoot_second_carrier _ _ _
      (P.vert_unit a) (P.vert_unit b) (fun h=>ae (P.vert_injective h))
    have m₁ := (P.carriers_iff _).mpr ⟨a,b,ab,rfl⟩
    have m₂ := (P.carriers_iff _).mpr ⟨a,e,ae,rfl⟩
    intro reg
    exact eb (P.chords_at_same_anchor_inj a b e ab ae (regular_unique reg m₁ m₂ on h₂)).symm

#print axioms Polygon.gridFoot_vertex

theorem turn_inj_nonzero_local (u : Point R) (hu : u≠𝟘) : Function.Injective (turn u) := by
  intro a b eq
  have h : (u *ₚ (a -ₚ b))=𝟘 := by
    have e : u *ₚ (a -ₚ b)=(u *ₚ a) -ₚ (u *ₚ b) := by
      apply point_ext_rc <;> grind only [turn,Point.cmul,Point.sub]
    rw [e,eq]
    apply point_ext_rc <;> grind only [Point.sub]
  have z := turn_zero_left_injective u (a -ₚ b) hu h
  apply point_ext_rc
  · have t := congrArg Point.x z
    grind only [Point.sub]
  · have t := congrArg Point.y z
    grind only [Point.sub]

theorem conj_sub_ne_zero_local (a b : Point R) (ab : a≠b) : conj (a -ₚ b)≠𝟘 := by
  intro h
  apply ab
  apply point_ext_rc
  · have t := congrArg Point.x h
    grind only [conj,Point.sub]
  · have t := congrArg Point.y h
    grind only [conj,Point.sub]

theorem gridFoot_injective (a b : Point R) (ab : a≠b) (bu : b.normSq=1) :
    Function.Injective (diameterGridFoot a b) := by
  intro e f h
  apply turn_injective b bu
  apply turn_inj_nonzero_local (conj (a -ₚ b)) (conj_sub_ne_zero_local a b ab)
  unfold diameterGridFoot at h
  apply point_ext_rc
  · have t := congrArg Point.x h
    grind only [Point.sub]
  · have t := congrArg Point.y h
    grind only [Point.sub]

theorem turn_opposite_right_local (u p : Point R) :
    u *ₚ opposite p=opposite (u *ₚ p) := by
  apply point_ext_rc <;> grind only [turn,Point.cmul,opposite]

theorem odd_cpow_opposite_local (x : Point R) (n : Nat) (h : n%2=1) :
    (opposite x).cpow n=opposite (x.cpow n) := by
  have sq : (opposite x).cpow 2=x.cpow 2 := by
    change (𝟙 *ₚ opposite x) *ₚ opposite x=(𝟙 *ₚ x) *ₚ x
    rw [turn_identity,turn_identity]
    apply point_ext_rc <;> grind only [turn,Point.cmul,opposite]
  have n_eq : n=2*(n/2)+1 := by omega
  calc
    (opposite x).cpow n = (opposite x).cpow (2*(n/2)+1) := congrArg _ n_eq
    _ = opposite (x.cpow (2*(n/2)+1)) := by
      rw [turn_pows,←root_power_power,sq,root_power_power,turn_pows]
      rw [show (opposite x).cpow 1=opposite x from turn_identity _,show x.cpow 1=x from turn_identity _]
      exact turn_opposite_right_local _ _
    _ = opposite (x.cpow n) := congrArg (fun j=>opposite (x.cpow j)) n_eq.symm

theorem Polygon.no_opposite_vertices_local {n : Nat} (P : Polygon n) (odd : n%2=1)
    (i j : Fin n) : P.vert i≠opposite (P.vert j) := by
  intro h
  have w (i : Fin n) : (P.vert i).cpow n=𝟙 := by
    change (P.gen.cpow i.val).cpow n=_
    rw [root_power_power,Nat.mul_comm,P.gen_pow_multiple]
  have e := w i
  rw [h,odd_cpow_opposite_local _ _ odd,w j] at e
  have x := congrArg Point.x e
  change -(1:R)=1 at x
  grind only

theorem Polygon.gridFoot_swap_disjoint {n : Nat} (P : Polygon n) (odd : n%2=1)
    (a b e f : Fin n) (ab : a≠b) : P.gridFoot a b e≠P.gridFoot b a f := by
  intro h
  let w := conj (P.vert a -ₚ P.vert b)
  have wn : w≠𝟘 := conj_sub_ne_zero_local _ _ (fun h=>ab (P.vert_injective h))
  have rev : conj (P.vert b -ₚ P.vert a)=opposite w := by
    dsimp only [w]
    apply point_ext_rc <;> grind only [conj,Point.sub,opposite]
  have l : P.gridFoot a b e=(P.vert a +ₚ P.vert b) -ₚ (w *ₚ (P.vert b *ₚ P.vert e)) := rfl
  have r : P.gridFoot b a f=(P.vert b +ₚ P.vert a) -ₚ ((opposite w) *ₚ (P.vert a *ₚ P.vert f)) := by
    unfold Polygon.gridFoot diameterGridFoot
    rw [rev]
  rw [l,r,rootTurn_comm (opposite w),turn_opposite_right_local,rootTurn_comm (P.vert a *ₚ P.vert f) w] at h
  have eq : w *ₚ (P.vert b *ₚ P.vert e)=opposite (w *ₚ (P.vert a *ₚ P.vert f)) := by
    apply point_ext_rc
    · have g := congrArg Point.x h; grind only [Point.add,Point.sub]
    · have g := congrArg Point.y h; grind only [Point.add,Point.sub]
  rw [←turn_opposite_right_local] at eq
  have z := turn_inj_nonzero_local w wn eq
  rw [←P.shift_vert,←P.shift_vert] at z
  exact P.no_opposite_vertices_local odd _ _ z

#print axioms Polygon.gridFoot_swap_disjoint

noncomputable def Polygon.dualGridVertices {n : Nat} (P : Polygon n) (a b : Fin n) : List (Point R) :=
  ((List.finRange n).erase b |>.map (P.gridFoot a b)) ++
  ((List.finRange n).erase a |>.map (P.gridFoot b a))

theorem Polygon.dualGridVertices_length {n : Nat} (P : Polygon n) (a b : Fin n) :
    (P.dualGridVertices a b).length=2*n-2 := by
  unfold Polygon.dualGridVertices
  simp only [List.length_append,List.length_map,List.length_erase_of_mem (List.mem_finRange _),List.length_finRange]
  omega

theorem Polygon.dualGridVertices_nodup {n : Nat} (P : Polygon n) (odd : n%2=1)
    (a b : Fin n) (ab : a≠b) : (P.dualGridVertices a b).Nodup := by
  have inj (a b : Fin n) (ab : a≠b) : Function.Injective (P.gridFoot a b) :=
    fun _ _ h=>P.vert_injective (gridFoot_injective _ _ (fun h=>ab (P.vert_injective h)) (P.vert_unit b) h)
  have nd (a b : Fin n) (ab : a≠b) : (((List.finRange n).erase b).map (P.gridFoot a b)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact (((List.nodup_finRange _).erase b)).imp (fun h z=>h (inj a b ab z))
  apply List.nodup_append.mpr
  refine ⟨nd a b ab,nd b a (Ne.symm ab),?_⟩
  intro p hp q hq
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hq
  exact P.gridFoot_swap_disjoint odd a b e f ab

theorem Polygon.dualGridVertices_spec {n : Nat} (P : Polygon n) (a b : Fin n) (ab : a≠b)
    {p : Point R} (h : p∈P.dualGridVertices a b) :
    (P.chord a b ab).has p ∧ ¬regular P.carriers P.marks p := by
  rcases List.mem_append.mp h with l|r
  · obtain ⟨e,m,rfl⟩ := List.mem_map.mp l
    exact P.gridFoot_vertex a b e ab ((List.Nodup.mem_erase_iff (List.nodup_finRange _)).mp m).1
  · obtain ⟨e,m,rfl⟩ := List.mem_map.mp r
    have g := P.gridFoot_vertex b a e (Ne.symm ab) ((List.Nodup.mem_erase_iff (List.nodup_finRange _)).mp m).1
    have rev : P.chord a b ab=P.chord b a (Ne.symm ab) :=
      diameterCarrier_symm _ _ (fun h=>ab (P.vert_injective h))
    rwa [rev]

theorem Polygon.exists_two_n_minus_two_vertices {n : Nat} (P : Polygon n) (odd : n%2=1)
    (a b : Fin n) (ab : a≠b) :
    ∃ V : List (Point R), V.Nodup ∧ V.length=2*n-2 ∧
       ∀ p∈V, (P.chord a b ab).has p ∧ ¬regular P.carriers P.marks p :=
  ⟨P.dualGridVertices a b,P.dualGridVertices_nodup odd a b ab,P.dualGridVertices_length a b,
   fun _ hm=>P.dualGridVertices_spec a b ab hm⟩

#print axioms Polygon.exists_two_n_minus_two_vertices
end A359AllOrder
