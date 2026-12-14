import ConnectedPaths

namespace A359Topology
open AwgnCompletion Lean.Grind IntCap
local notation "R" => RatCompletion

def Near (p q : Point R) (e : R) : Prop :=
  q.x-p.x<e ∧ p.x-q.x<e ∧ q.y-p.y<e ∧ p.y-q.y<e

def BoxOpenIn (S U : PlaneSet) : Prop :=
  ∀ p, S p → U p → ∃ e : R, 0<e ∧ ∀ q, S q→Near p q e→U q

def BoxClosure (S : PlaneSet) (p : Point R) : Prop :=
  ∀ e : R,0<e→∃ q, S q ∧ Near p q e

def BoxConnected (S : PlaneSet) : Prop :=
  ∀ U V : PlaneSet, BoxOpenIn S U → BoxOpenIn S V →
    (∀ p,S p→U p∨V p) → (∀ p,S p→U p→V p→False) →
    ∀ a b, S a → S b → U a → V b → False

theorem near_seq (p : Point R) (x : Nat→Point R) (h : SeqConvergesPoint x p)
    (e : R) (he : 0<e) : ∃ N, ∀ n,N≤n→Near p (x n) e := by
  obtain ⟨N,H⟩ := h.1 e he
  obtain ⟨M,J⟩ := h.2 e he
  exact ⟨max N M,fun n h =>
    let u := H n (by omega)
    let v := J n (by omega)
    ⟨u.1,u.2,v.1,v.2⟩⟩

theorem seq_of_approach (p : Point R) (x : Nat→Point R)
    (h : ∀ n,Near p (x n) (approach n)) : SeqConvergesPoint x p := by
  constructor <;> intro e he
  · obtain ⟨N,H⟩ := approach_limit e he
    exact ⟨N,fun n hn=>by have := H n hn;have := (h n).1;have := (h n).2.1;grind⟩
  · obtain ⟨N,H⟩ := approach_limit e he
    exact ⟨N,fun n hn=>by have := H n hn;have := (h n).2.2.1;have := (h n).2.2.2;grind⟩

theorem relOpen_iff_boxOpenIn (S U : PlaneSet) : RelOpen S U ↔ BoxOpenIn S U := by
  constructor
  · intro h p hp hu
    classical
    by_cases E : ∃ e : R,0<e ∧ ∀ q,S q→Near p q e→ U q
    · exact E
    · have H (n : Nat) : ∃ q, S q ∧ Near p q (approach n) ∧ ¬ U q := by
        by_cases HH : ∃ q, S q ∧ Near p q (approach n) ∧ ¬ U q
        · exact HH
        · exact False.elim (E ⟨approach n,(approach_bounds n).1,fun q hq hq' =>
            Classical.byContradiction fun u => HH ⟨q,hq,hq',u⟩⟩)
      let x := fun n=>Classical.choose (H n)
      have xh (n : Nat) : S (x n) ∧ Near p (x n) (approach n) ∧ ¬ U (x n) :=
        Classical.choose_spec (H n)
      obtain ⟨N,Q⟩ := h p hp hu x (fun n=>(xh n).1) (seq_of_approach p x fun n=>(xh n).2.1)
      exact False.elim ((xh N).2.2 (Q N (by omega)))
  · intro h p hp hu x hx conv
    obtain ⟨e,ep,E⟩ := h p hp hu
    obtain ⟨N,H⟩ := near_seq p x conv e ep
    exact ⟨N,fun n hn=>E (x n) (hx n) (H n hn)⟩

theorem seqClosure_iff_boxClosure (S : PlaneSet) (p : Point R) :
    SeqClosure S p ↔ BoxClosure S p := by
  constructor
  · rintro ⟨q,hq,x,y⟩ e he
    obtain ⟨N,H⟩ := near_seq p q ⟨x,y⟩ e he
    exact ⟨q N,hq N,H N (by omega)⟩
  · intro h
    classical
    have Q n := h (approach n) (approach_bounds n).1
    let q := fun n=>Classical.choose (Q n)
    have hq n : S (q n) ∧ Near p (q n) (approach n) := Classical.choose_spec (Q n)
    have L := seq_of_approach p q (fun n=>(hq n).2)
    exact ⟨q,fun n=>(hq n).1,L.1,L.2⟩

theorem connected_iff_boxConnected (S : PlaneSet) : Connected S ↔ BoxConnected S := by
  constructor
  · intro h U V hU hV
    exact h U V ((relOpen_iff_boxOpenIn S U).mpr hU) ((relOpen_iff_boxOpenIn S V).mpr hV)
  · intro h U V hU hV
    exact h U V ((relOpen_iff_boxOpenIn S U).mp hU) ((relOpen_iff_boxOpenIn S V).mp hV)

#print axioms connected_iff_boxConnected
#print axioms seqClosure_iff_boxClosure
end A359Topology
