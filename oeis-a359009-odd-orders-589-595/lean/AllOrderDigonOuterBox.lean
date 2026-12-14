import AllOrderDigonInside

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion

theorem restrict_open {A B U : PlaneSet} (hsub : ∀ x,A x→B x)
    (h : RelOpen B U) : RelOpen A U := by
  intro p hp hu x hx conv
  exact h p (hsub p hp) hu x (fun n=>hsub _ (hx n)) conv

theorem connected_union_at (A B : PlaneSet) (connA : Connected A) (connB : Connected B)
    (x : Point R) (hxA : A x) (hxB : B x) : Connected (fun q=>A q∨B q) := by
  intro U V ou ov cover disj p q hp hq up vq
  have left : ∀ a b,A a→A b→U a→V b→False :=
    connA U V (restrict_open (fun _ h=>Or.inl h) ou)
      (restrict_open (fun _ h=>Or.inl h) ov)
      (fun a h=>cover a (Or.inl h)) (fun a h=>disj a (Or.inl h))
  have right : ∀ a b,B a→B b→U a→V b→False :=
    connB U V (restrict_open (fun _ h=>Or.inr h) ou)
      (restrict_open (fun _ h=>Or.inr h) ov)
      (fun a h=>cover a (Or.inr h)) (fun a h=>disj a (Or.inr h))
  rcases cover x (Or.inl hxA) with ux|vx
  · exact hq.elim (fun h=>left x q hxA h ux vq) (fun h=>right x q hxB h ux vq)
  · exact hp.elim (fun h=>left p x h hxA up vx) (fun h=>right p x h hxB up vx)

theorem component_symm {S : PlaneSet} {p q : Point R}
    (h : ConnectedComponent S p q) : ConnectedComponent S q p := by
  obtain ⟨A,con,sub,hp,hq⟩ := h
  exact ⟨A,con,sub,hq,hp⟩

theorem component_trans {S : PlaneSet} {p q z : Point R}
    (f : ConnectedComponent S p q) (g : ConnectedComponent S q z) :
    ConnectedComponent S p z := by
  obtain ⟨A,conA,subA,hp,hq⟩ := f
  obtain ⟨B,conB,subB,hq',hz⟩ := g
  exact ⟨fun x=>A x∨B x,connected_union_at A B conA conB q hq hq',
    fun x h=>h.elim (subA x) (subB x),Or.inl hp,Or.inr hz⟩

theorem connected_if_closed_under_mix (S : PlaneSet)
    (h : ∀ a b,S a→S b→∀ t : R,0≤t→t≤1→S (mix a b t)) : Connected S := by
  apply connected_of_paths
  intro a b ha hb
  exact ⟨mix a b,mix_continuous a b,mix_zero a b,mix_one a b,h a b ha hb⟩

def outsideBox (B : R) (p : Point R) : Prop :=
  ((B≤p.x ∨ B≤p.y) ∨ p.x≤ -B) ∨ p.y≤ -B

theorem outsideBox_connected (B : R) : Connected (outsideBox B) := by
  have xge : Connected (fun p=>B≤p.x) := by
    apply connected_if_closed_under_mix
    intro a b ha hb t l u
    have q := mul_nonneg (show 0≤1-t by grind) (show 0≤a.x-B by grind)
    have w := mul_nonneg l (show 0≤b.x-B by grind)
    change B≤(mix a b t).x
    grind [mix,scale,Point.add]
  have yge : Connected (fun p=>B≤p.y) := by
    apply connected_if_closed_under_mix
    intro a b ha hb t l u
    have q := mul_nonneg (show 0≤1-t by grind) (show 0≤a.y-B by grind)
    have w := mul_nonneg l (show 0≤b.y-B by grind)
    change B≤(mix a b t).y
    grind [mix,scale,Point.add]
  have xle : Connected (fun p=>p.x≤ -B) := by
    apply connected_if_closed_under_mix
    intro a b ha hb t l u
    have q := mul_nonneg (show 0≤1-t by grind) (show 0≤ -B-a.x by grind)
    have w := mul_nonneg l (show 0≤ -B-b.x by grind)
    change (mix a b t).x≤ -B
    grind [mix,scale,Point.add]
  have yle : Connected (fun p=>p.y≤ -B) := by
    apply connected_if_closed_under_mix
    intro a b ha hb t l u
    have q := mul_nonneg (show 0≤1-t by grind) (show 0≤ -B-a.y by grind)
    have w := mul_nonneg l (show 0≤ -B-b.y by grind)
    change (mix a b t).y≤ -B
    grind [mix,scale,Point.add]
  have hi : Connected (fun p=>B≤p.x∨B≤p.y) :=
    connected_union_at _ _ xge yge ⟨B,B⟩ (by grind) (by grind)
  have h₃ : Connected (fun p=>(B≤p.x∨B≤p.y)∨p.x≤ -B) :=
    connected_union_at _ _ hi xle ⟨-B,B⟩ (Or.inr (by grind)) (by grind)
  exact connected_union_at _ _ h₃ yle ⟨B,-B⟩ (Or.inl (Or.inl (by grind))) (by grind)

def unbounded (A : PlaneSet) : Prop :=
  ¬ (∃ B : R,∀ q,A q→-B<q.x∧q.x<B∧-B<q.y∧q.y<B)

theorem unbounded_reaches_outer (S : PlaneSet) (B : R) (out : ∀ p,outsideBox B p→S p)
    (p : Point R) (hp : unbounded (ConnectedComponent S p)) :
    ConnectedComponent S p ⟨B,B⟩ := by
  classical
  have reach : ∃ a,ConnectedComponent S p a ∧ outsideBox B a := by
    by_cases g : ∃ a,ConnectedComponent S p a ∧ outsideBox B a
    · exact g
    · exfalso
      apply hp
      refine ⟨B,?_⟩
      intro a fa
      have h : ¬ outsideBox B a := fun b=>g ⟨a,fa,b⟩
      unfold outsideBox at h
      grind
  obtain ⟨a,pa,ha⟩ := reach
  apply component_trans pa
  exact ⟨outsideBox B,outsideBox_connected B,out,ha,Or.inl (Or.inl (Or.inl (by grind)))⟩

theorem unique_unbounded_component (S : PlaneSet) (B : R)
    (out : ∀ p,outsideBox B p→S p) (p q : Point R)
    (hp : unbounded (ConnectedComponent S p))
    (hq : unbounded (ConnectedComponent S q)) :
    ConnectedComponent S p q := by
  exact component_trans (unbounded_reaches_outer S B out p hp)
    (component_symm (unbounded_reaches_outer S B out q hq))

#print axioms outsideBox_connected
#print axioms unique_unbounded_component
end A359AllOrder
