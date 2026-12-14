import ConnectedPaths

namespace A359Topology
open AwgnCompletion A359IVT Lean.Grind IntCap
local notation "R" => RatCompletion

theorem connected_component_is_crescent (c : CapData) (hc : Admissible c)
    (other : PlaneSet) (clear : ∀ p,c.insideClosed p→¬other p)
    (a b : Point R) (ha : c.inside a) :
    ConnectedComponent (c.off other) a b ↔ c.inside b := by
  constructor
  · rintro ⟨S,hS,inc,haS,hbS⟩
    have l : c.powerSmall a<0 := by unfold CapData.powerSmall;have := ha.1;grind
    have r : 0<c.powerLarge a := by unfold CapData.powerLarge;have := ha.2;grind
    have l' := connected_neg_rigid S _ hS (sc_powerSmall c) (fun p hp=>(inc p hp).1) a b haS hbS l
    have r' := connected_pos_rigid S _ hS (sc_powerLarge c) (fun p hp=>(inc p hp).2.1) a b haS hbS r
    unfold CapData.inside CapData.powerSmall CapData.powerLarge at *
    grind
  · intro hb
    refine ⟨c.inside,connected_of_paths _ (cap_inside_path c hc),?_,ha,hb⟩
    intro p hp
    have cl : c.insideClosed p := ⟨by have := hp.1;grind,by have := hp.2;grind⟩
    refine ⟨?_,?_,clear p cl⟩
    · unfold CapData.powerSmall;have := hp.1;grind
    · unfold CapData.powerLarge;have := hp.2;grind

theorem connected_zero_rigid (S : PlaneSet) (f g : Point R → R)
    (hS : Connected S) (cf : ScalarContinuous f) (cg : ScalarContinuous g)
    (H : ∀ p,S p→(f p=0∧g p≠0)∨(f p≠0∧g p=0))
    (a b : Point R) (ha : S a) (hb : S b) (hf : f a=0) : f b=0 := by
  let E := fun p=>f p*f p-g p*g p
  have CE := sc_sub (sc_mul cf cf) (sc_mul cg cg)
  have nz p (hp : S p) : E p≠0 := by
    rcases H p hp with h|h
    · have hh := sq_pos_of_ne h.2; dsimp [E];rw [h.1];grind
    · have hh := sq_pos_of_ne h.1; dsimp [E];rw [h.2];grind
  have e0 : E a<0 := by
    rcases H a ha with h|h
    · have hh := sq_pos_of_ne h.2;dsimp [E];rw [h.1];grind
    · exact False.elim (h.1 hf)
  have e1 := connected_neg_rigid S E hS CE nz a b ha hb e0
  rcases H b hb with h|h
  · exact h.1
  · have hh := sq_pos_of_ne h.1;dsimp [E] at e1;rw [h.2] at e1;grind

theorem small_arc_connected_edge (c : CapData) (hc : Admissible c) (g : Point R → R)
    (cg : ScalarContinuous g) (clear : ∀ p,c.insideClosed p→g p≠0)
    (a b : Point R) (ha : c.smallArc a) :
    ConnectedComponent (c.broadRegular g) a b ↔ c.smallArc b := by
  constructor
  · rintro ⟨S,hS,inc,haS,hbS⟩
    let f := c.powerSmall
    let h := c.powerLarge
    have z : f a=0 := (small_boundary_signs c hc a ha).1
    have all (t : Point R) (ht : S t) : f t=0 :=
      connected_zero_rigid S f (fun u=>h u*g u) hS (sc_powerSmall c)
        (sc_mul (sc_powerLarge c) cg)
        (fun u hu => broken_zero_labels _ _ _ (inc u hu))
        a t haS ht z
    have pos := connected_pos_rigid S h hS (sc_powerLarge c)
      (fun t ht => by have e := all t ht; rcases inc t ht with j|j|j <;> dsimp [f,h] at * <;> grind)
      a b haS hbS (small_boundary_signs c hc a ha).2
    exact (smallArc_iff c hc b).mpr ⟨all b hbS,pos⟩
  · intro hb
    refine ⟨c.smallArc,connected_of_paths _ (left_arc_path c),?_,ha,hb⟩
    intro p hp
    have A := small_boundary_signs c hc p hp
    have CL := (smallArc_frontier c hc p hp).2
    exact Or.inl ⟨A.1,by grind,clear p CL⟩

theorem large_arc_connected_edge (c : CapData) (hc : Admissible c) (g : Point R → R)
    (cg : ScalarContinuous g) (clear : ∀ p,c.insideClosed p→g p≠0)
    (a b : Point R) (ha : c.largeArc a) :
    ConnectedComponent (c.broadRegular g) a b ↔ c.largeArc b := by
  constructor
  · rintro ⟨S,hS,inc,haS,hbS⟩
    let f := c.powerLarge
    let h := c.powerSmall
    have z : f a=0 := (large_boundary_signs c hc a ha).1
    have all (t : Point R) (ht : S t) : f t=0 :=
      connected_zero_rigid S f (fun u=>h u*g u) hS (sc_powerLarge c)
        (sc_mul (sc_powerSmall c) cg)
        (fun u hu => broken_zero_labels _ _ _ (by
          rcases inc u hu with j|j|j
          · exact Or.inr (Or.inl ⟨j.2.1,j.1,j.2.2⟩)
          · exact Or.inl ⟨j.2.1,j.1,j.2.2⟩
          · exact Or.inr (Or.inr ⟨j.2.1,j.1,j.2.2⟩))) a t haS ht z
    have neg := connected_neg_rigid S h hS (sc_powerSmall c)
      (fun t ht => by have e := all t ht; rcases inc t ht with j|j|j <;> dsimp [f,h] at * <;> grind)
      a b haS hbS (large_boundary_signs c hc a ha).2
    exact (largeArc_iff c hc b).mpr ⟨all b hbS,neg⟩
  · intro hb
    refine ⟨c.largeArc,connected_of_paths _ (right_arc_path c),?_,ha,hb⟩
    intro p hp
    have A := large_boundary_signs c hc p hp
    have CL := (largeArc_frontier c hc p hp).2
    exact Or.inr (Or.inl ⟨by grind,A.1,clear p CL⟩)

def ConnectedEdgeOf (S E : PlaneSet) : Prop :=
  ∃ a, S a ∧ ∀ p, E p ↔ ConnectedComponent S a p

theorem connected_refl (S : PlaneSet) (a : Point R) (h : S a) : ConnectedComponent S a a :=
  ⟨(fun b=>b=a),connected_of_paths _ (fun p q hp hq=>by
    subst p;subst q;exact path_refl _ _ rfl),fun _ hp=>hp.symm ▸ h,rfl,rfl⟩

theorem exactly_two_boundary_connected (c : CapData) (hc : Admissible c) (g : Point R → R)
    (cg : ScalarContinuous g) (clear : ∀ p,c.insideClosed p→g p≠0) :
    ConnectedEdgeOf (c.broadRegular g) c.smallArc ∧
      ConnectedEdgeOf (c.broadRegular g) c.largeArc ∧ c.smallArc ≠ c.largeArc ∧
      ∀ E, ConnectedEdgeOf (c.broadRegular g) E →
        (∀ p, E p → c.onFrontier p) → E=c.smallArc ∨ E=c.largeArc := by
  let p₁ : Point R := ⟨c.left 0,0⟩
  let p₂ : Point R := ⟨c.right 0,0⟩
  have hp₁ : c.smallArc p₁ := ⟨by have := hc.hpos;grind,rfl⟩
  have hp₂ : c.largeArc p₂ := ⟨by have := hc.hpos;grind,rfl⟩
  have hreg₁ : c.broadRegular g p₁ := ((frontier_regular_iff c hc g clear p₁).mpr (Or.inl hp₁)).2
  have hreg₂ : c.broadRegular g p₂ := ((frontier_regular_iff c hc g clear p₂).mpr (Or.inr hp₂)).2
  refine ⟨⟨p₁,hreg₁,fun q => (small_arc_connected_edge c hc g cg clear p₁ q hp₁).symm⟩,
    ⟨p₂,hreg₂,fun q => (large_arc_connected_edge c hc g cg clear p₂ q hp₂).symm⟩,?_,?_⟩
  · intro h
    have e : c.largeArc p₁ := h ▸ hp₁
    have l := small_boundary_signs c hc p₁ hp₁
    have r := large_boundary_signs c hc p₁ e
    grind
  · intro E hE hF
    obtain ⟨p,hreg,eq⟩ := hE
    have ep := (eq p).mpr (connected_refl (c.broadRegular g) p hreg)
    rcases (frontier_regular_iff c hc g clear p).mp ⟨hF p ep,hreg⟩ with a|b
    · exact Or.inl (funext fun q => propext ((eq q).trans (small_arc_connected_edge c hc g cg clear p q a)))
    · exact Or.inr (funext fun q => propext ((eq q).trans (large_arc_connected_edge c hc g cg clear p q b)))

#print axioms connected_component_is_crescent
#print axioms exactly_two_boundary_connected
end A359Topology
