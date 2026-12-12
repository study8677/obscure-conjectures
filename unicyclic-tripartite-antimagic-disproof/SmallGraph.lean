import ThreeLeaves

namespace AntimagicTriangle.ThreeLeaves

inductive V
  | hub : H → V
  | leaf : H → L → V
  deriving DecidableEq

def adj : V → V → Prop
  | .hub a, .hub b => a≠b
  | .hub a, .leaf b _ => a=b
  | .leaf a _, .hub b => a=b
  | .leaf _ _, .leaf _ _ => False

theorem no_loops (v : V) : ¬ adj v v := by cases v <;> simp [adj]

theorem symmetric {v w : V} : adj v w → adj w v := by
  cases v <;> cases w <;> simp [adj] <;> intro h <;> (first | exact fun he => h he.symm | exact h.symm)

theorem connected_to_zero (v : V) : v=V.hub 0 ∨ adj v (V.hub 0) ∨
    ∃ u, adj v u ∧ adj u (V.hub 0) := by
  cases v with
  | hub a =>
    by_cases h : a=0
    · exact Or.inl (by simp [h])
    · exact Or.inr (Or.inl h)
  | leaf a j =>
    by_cases h : a=0
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨V.hub a,rfl,h⟩)

def color : V → Nat
  | .hub a => a.val
  | .leaf a _ => (a.val+1)%3

theorem proper_partition (v w : V) (h : adj v w) : color v ≠ color w := by
  cases v <;> cases w <;> simp [adj,color] at * <;>
    (try subst_vars) <;> (try omega)
  exact fun he => h (Fin.ext he)

theorem core_only_distinct_neighbors (a b c : V) (hb : adj a b)
    (hc : adj a c) (hne : b≠c) : ∃ i, a=V.hub i := by
  cases a with
  | hub i => exact ⟨i,rfl⟩
  | leaf i j =>
    cases b <;> cases c <;> simp [adj] at hb hc <;> subst_vars <;> contradiction

theorem triangle_core :
    adj (V.hub 0) (V.hub 1) ∧ adj (V.hub 1) (V.hub 2) ∧ adj (V.hub 2) (V.hub 0) :=
  ⟨by unfold adj; decide,by unfold adj; decide,by unfold adj; decide⟩

def weight (f : I → Nat) : V → Nat
  | .hub a => W f a
  | .leaf a j => leafW f a j

theorem proper_iff_edges (f : I → Nat) :
    proper f ↔ ∀ v w, adj v w → weight f v ≠ weight f w := by
  constructor
  · intro h v w hv
    cases v with
    | hub a =>
      cases w with
      | hub b => exact h.1 a b hv
      | leaf b j =>
        change a=b at hv
        subst b
        exact h.2 a j
    | leaf a j =>
      cases w with
      | hub b =>
        change a=b at hv
        subst b
        intro he
        exact h.2 a j he.symm
      | leaf b k => exact False.elim hv
  · intro h
    exact ⟨fun a b hab => h (.hub a) (.hub b) hab,
      fun a j => h (.hub a) (.leaf a j) rfl⟩

end AntimagicTriangle.ThreeLeaves
