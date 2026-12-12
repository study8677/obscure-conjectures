import Lower

namespace AntimagicTriangle

abbrev Vertex := Fin 57
abbrev EdgeId := Fin 57
abbrev Item := Fin 114

def src (e : EdgeId) : Vertex :=
  ⟨if e.val<2 then 0 else if e.val=2 then 1 else (e.val-3)/18, by split <;> (try split) <;> omega⟩
def dst (e : EdgeId) : Vertex :=
  ⟨if e.val=0 then 1 else if e.val<3 then 2 else e.val, by split <;> (try split) <;> omega⟩

def adjacent (u v : Vertex) : Prop :=
  ∃ e : EdgeId, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)

def vertexItem (v : Vertex) : Item := ⟨v.val, by omega⟩
def edgeItem (e : EdgeId) : Item := ⟨e.val+57, by omega⟩

def touching (v : Vertex) (e : EdgeId) : Bool :=
  src e == v || dst e == v

def incident (v : Vertex) : List Item :=
  vertexItem v :: ((List.ofFn (fun e : EdgeId => e)).filter (touching v)).map edgeItem

def weight (label : Item → Nat) (v : Vertex) : Nat :=
  ((incident v).map label).sum

def valid (label : Item → Nat) : Prop :=
  (∀ i, 1 ≤ label i ∧ label i ≤ 114) ∧
  (∀ i j, label i = label j → i = j) ∧
  (∀ k : Item, ∃ i : Item, label i = k.val+1)

def proper (label : Item → Nat) : Prop :=
  ∀ e : EdgeId, weight label (src e) ≠ weight label (dst e)

set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

theorem edge_order : ∀ e, (src e).val < (dst e).val := by decide

theorem edge_unique : ∀ a b : EdgeId, src a=src b → dst a=dst b → a=b := by decide

def hub (v : Vertex) : Vertex := ⟨(v.val-3)/18, by omega⟩

theorem leaf_incidence (v : Vertex) (hv : 3 ≤ v.val) (e : EdgeId)
    (h : src e=v ∨ dst e=v) : e=v ∧ src e=hub v ∧ dst e=v := by
  have hs : (src e).val < 3 := by
    simp only [src]
    split <;> (try split) <;> omega
  have hd : dst e=v := by
    rcases h with h | h
    · simp [h] at hs
      omega
    · exact h
  have he := congrArg Fin.val hd
  simp only [dst] at he
  have hv' : 3 ≤ e.val := by
    split at he <;> (try split at he) <;> omega
  have hEq : e=v := by
    apply Fin.ext
    simpa [show ¬ e.val=0 by omega, show ¬ e.val<3 by omega] using he
  subst e
  exact ⟨rfl, by simp [src, hub, show ¬ v.val<2 by omega, show ¬ v.val=2 by omega], hd⟩

theorem leaf_unique_neighbor (v u : Vertex) (hv : 3 ≤ v.val)
    (h : adjacent v u) : u=hub v := by
  obtain ⟨e,h|h⟩ := h
  · have x := leaf_incidence v hv e (Or.inl h.1)
    rw [h.1] at x
    have hb := edge_order e
    rw [h.1, x.2.2] at hb
    omega
  · exact h.1.symm.trans (leaf_incidence v hv e (Or.inr h.2)).2.1

theorem leaf_attached (v : Vertex) (hv : 3 ≤ v.val) : adjacent v (hub v) := by
  exact ⟨v, Or.inr ⟨by simp [src,hub,show ¬ v.val<2 by omega,show ¬ v.val=2 by omega],
    by simp [dst,show ¬ v.val=0 by omega,show ¬ v.val<3 by omega]⟩⟩

theorem zero_one : adjacent 0 1 := ⟨0, Or.inl ⟨rfl,rfl⟩⟩
theorem zero_two : adjacent 0 2 := ⟨1, Or.inl ⟨rfl,rfl⟩⟩
theorem one_two : adjacent 1 2 := ⟨2, Or.inl ⟨rfl,rfl⟩⟩

theorem adj_symm {u v : Vertex} : adjacent u v → adjacent v u := by
  rintro ⟨e, h|h⟩
  · exact ⟨e, Or.inr h⟩
  · exact ⟨e, Or.inl h⟩

theorem hub_to_zero (v : Vertex) (hv : v.val<3) : v=0 ∨ adjacent v 0 := by
  have hc : v.val=0 ∨ v.val=1 ∨ v.val=2 := by omega
  rcases hc with h|h|h
  · exact Or.inl (Fin.ext h)
  · have he : v=1 := Fin.ext h
    exact Or.inr (he ▸ adj_symm zero_one)
  · have he : v=2 := Fin.ext h
    exact Or.inr (he ▸ adj_symm zero_two)

theorem path_to_zero (v : Vertex) :
    v=0 ∨ adjacent v 0 ∨ ∃ u, adjacent v u ∧ adjacent u 0 := by
  by_cases hv : v.val<3
  · exact (hub_to_zero v hv).imp_right Or.inl
  · rcases hub_to_zero (hub v) (by simp [hub]; omega) with he|he
    · exact Or.inr (Or.inl (he ▸ leaf_attached v (by omega)))
    · exact Or.inr (Or.inr ⟨hub v,leaf_attached v (by omega),he⟩)

def color (v : Vertex) : Nat := if v.val<3 then v.val else ((hub v).val+1)%3

theorem color_range : ∀ v, color v < 3 := by decide
theorem color_proper : ∀ e : EdgeId, color (src e) ≠ color (dst e) := by decide

theorem cycle_vertex_core {v a b : Vertex} (ha : adjacent v a)
    (hb : adjacent v b) (hne : a≠b) : v.val < 3 := by
  by_cases hc : v.val<3
  · exact hc
  · exfalso
    exact hne ((leaf_unique_neighbor v a (by omega) ha).trans
    (leaf_unique_neighbor v b (by omega) hb).symm)

theorem incident_nodup : ∀ v, (incident v).Nodup := by decide
theorem incident_len : ∀ v : Vertex, (incident v).length = if v.val<3 then 21 else 2 := by decide

def labels (i : Item) : Nat :=
  if i.val<3 then i.val+1
  else if i.val<57 then 63-i.val
  else if i.val<60 then i.val-53 else i.val+1

theorem label_range : ∀ i, 1 ≤ labels i ∧ labels i ≤ 114 := by decide

def inverseLabel (k : Item) : Item :=
  ⟨if k.val<3 then k.val else if k.val<6 then k.val+54
    else if k.val<60 then 62-k.val else k.val, by split <;> (try split) <;> (try split) <;> omega⟩

theorem explicit_inverse_left : ∀ i : Item, inverseLabel ⟨labels i-1, by
    have h := label_range i; omega⟩=i := by decide
theorem explicit_inverse_right : ∀ k : Item, labels (inverseLabel k)=k.val+1 := by decide

theorem labels_valid : valid labels := by
  refine ⟨label_range, ?_, fun k => ⟨inverseLabel k,explicit_inverse_right k⟩⟩
  intro i j he
  have h := explicit_inverse_left i
  have h' := explicit_inverse_left j
  have hfin : (⟨labels i-1, by have := label_range i; omega⟩ : Item)
      = ⟨labels j-1, by have := label_range j; omega⟩ := Fin.ext (by simp [he])
  exact h.symm.trans ((congrArg inverseLabel hfin).trans h')

theorem label_profile : ∀ v : Vertex,
    weight labels v = if v.val=0 then 1261 else if v.val=1 then 1587
      else if v.val=2 then 1913 else 121 := by decide

theorem labels_proper : proper labels := by unfold proper; decide

end AntimagicTriangle
