import AllOrderDigonSingleCarrier

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion

theorem magnitude_lt_square_plus (x : R) : -(x*x+2)<x ∧ x<x*x+2 := by
  have a := zsq_nonneg (x-1)
  have b := zsq_nonneg (x+1)
  grind

noncomputable def carrierBox (a : Carrier) : R := a.center.normSq+a.rsq+5

theorem carrierBox_positive (a : Carrier) : 0<carrierBox a := by
  have h := normSq_nonneg a.center
  have r := a.positive
  unfold carrierBox
  grind

theorem carrier_disk_strict_box (a : Carrier) (p : Point R)
    (h : (p.sub a.center).normSq≤a.rsq) :
    -carrierBox a<p.x∧p.x<carrierBox a∧-carrierBox a<p.y∧p.y<carrierBox a := by
  have hcx := magnitude_lt_square_plus a.center.x
  have hcy := magnitude_lt_square_plus a.center.y
  have hdx := magnitude_lt_square_plus (p.x-a.center.x)
  have hdy := magnitude_lt_square_plus (p.y-a.center.y)
  have sx := zsq_nonneg a.center.x
  have sy := zsq_nonneg a.center.y
  have dx := zsq_nonneg (p.x-a.center.x)
  have dy := zsq_nonneg (p.y-a.center.y)
  change (p.x-a.center.x)*(p.x-a.center.x)+(p.y-a.center.y)*(p.y-a.center.y)≤a.rsq at h
  unfold carrierBox Point.normSq
  exact ⟨by grind,by grind,by grind,by grind⟩

theorem some_box_contains_graph (L : List Carrier) :
    ∃ B : R,0<B ∧ ∀ p,drawn L p→-B<p.x∧p.x<B∧-B<p.y∧p.y<B := by
  induction L with
  | nil =>
    exact ⟨1,by grind,by simp [drawn]⟩
  | cons a L ih =>
    obtain ⟨B,hB,H⟩ := ih
    have A := carrierBox_positive a
    refine ⟨B+carrierBox a,by grind,?_⟩
    rintro p ⟨b,bm,bp⟩
    rcases List.mem_cons.mp bm with eq|sub
    · subst b
      change (p.sub a.center).normSq-a.rsq=0 at bp
      have g := carrier_disk_strict_box a p (by grind)
      grind
    · have g := H p ⟨b,sub,bp⟩
      grind

theorem away_contains_outer_box (L : List Carrier) :
    ∃ B : R,∀ p,outsideBox B p→away L p := by
  obtain ⟨B,_,H⟩ := some_box_contains_graph L
  exact ⟨B,fun p k d=>by have g := H p d; unfold outsideBox at k;grind⟩

theorem norm_turn_unit (u p : Point R) (hu : u.normSq=1) : (turn u p).normSq=p.normSq := by
  have E : (turn u p).normSq=u.normSq*p.normSq := by grind [turn,Point.cmul,Point.normSq]
  rw [hu] at E
  grind

theorem sq_lt_of_strict_box (x B : R) (lo : -B<x) (hi : x<B) : x*x<B*B := by
  have h := mul_pos (show 0<B-x by grind) (show 0<B+x by grind)
  grind

theorem unbounded_component_turn {L M u} (h : RotationOf L M u) (p : Point R)
    (unb : unbounded (ConnectedComponent (away L) p)) :
    unbounded (ConnectedComponent (away L) (turn u p)) := by
  rintro ⟨B,H⟩
  apply unb
  refine ⟨2*B*B+2,?_⟩
  intro q pq
  have rq := (turn_component_iff (away L) u h.unit h.away_iff p q).mpr pq
  obtain ⟨xl,xu,yl,yu⟩ := H (turn u q) rq
  have X := sq_lt_of_strict_box (turn u q).x B xl xu
  have Y := sq_lt_of_strict_box (turn u q).y B yl yu
  have E := norm_turn_unit u q h.unit
  have bx := magnitude_lt_square_plus q.x
  have by' := magnitude_lt_square_plus q.y
  have qx := zsq_nonneg q.x
  have qy := zsq_nonneg q.y
  grind [Point.normSq]

theorem RotationOf.stable_if_unbounded {L M u} (h : RotationOf L M u) (p : Point R)
    (unb : unbounded (ConnectedComponent (away L) p)) :
    ∀ q,ConnectedComponent (away L) p (turn u q) ↔ ConnectedComponent (away L) p q := by
  obtain ⟨B,out⟩ := away_contains_outer_box L
  exact stable_component_if_anchor_connected _ u h.unit h.away_iff p
    (unique_unbounded_component _ B out p (turn u p) unb (unbounded_component_turn h p unb))

#print axioms away_contains_outer_box
#print axioms RotationOf.stable_if_unbounded
end A359AllOrder
