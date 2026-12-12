import Witness

namespace AntimagicTriangle

theorem mapped_incidence_nodup {f : Item → Nat}
    (h : ∀ i j, f i=f j → i=j) (v : Vertex) : ((incident v).map f).Nodup := by
  change List.Pairwise (· ≠ ·) ((incident v).map f)
  rw [List.pairwise_map]
  exact (incident_nodup v).imp (fun hne hEq => hne (h _ _ hEq))

theorem hub_weight_lower {f : Item → Nat} (hf : valid f)
    (v : Vertex) (hv : v.val<3) : 231 ≤ weight f v := by
  have h := distinct_sum_bound 1 (mapped_incidence_nodup hf.2.1 v)
    (by intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact (hf.1 i).1)
  rw [List.length_map, incident_len v, ite_eq_left hv] at h
  exact h

theorem sum_upper {xs : List Nat} (a : Nat) (hx : ∀ x ∈ xs, x≤a) : xs.sum ≤ xs.length*a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hhead := hx x (by simp)
    have htail := ih (fun y hy => hx y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem leaf_weight_upper {f : Item → Nat} (hf : valid f)
    (v : Vertex) (hv : 3≤v.val) : weight f v ≤ 228 := by
  have h := sum_upper 114 (xs := (incident v).map f)
    (by intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact (hf.1 i).2)
  rw [List.length_map, incident_len v, ite_eq_right (by omega)] at h
  exact h

def hasThreeCover (f : Item → Nat) : Prop :=
  ∃ a b c : Nat, ∀ v : Vertex, weight f v=a ∨ weight f v=b ∨ weight f v=c

theorem no_three_cover {f : Item → Nat} (hvalid : valid f) (hp : proper f) :
    ¬ hasThreeCover f := by
  rintro ⟨a,b,c,h⟩
  have h0 : 231 ≤ weight f 0 := hub_weight_lower hvalid 0 (by decide)
  have h1 : 231 ≤ weight f 1 := hub_weight_lower hvalid 1 (by decide)
  have h2 : 231 ≤ weight f 2 := hub_weight_lower hvalid 2 (by decide)
  have h3 : weight f 3 ≤ 228 := leaf_weight_upper hvalid 3 (by decide)
  have h01 : weight f 0 ≠ weight f 1 := hp 0
  have h02 : weight f 0 ≠ weight f 2 := hp 1
  have h12 : weight f 1 ≠ weight f 2 := hp 2
  have x := h 0
  have y := h 1
  have z := h 2
  have w := h 3
  omega

theorem four_cover :
    ∀ v : Vertex, weight labels v = 121 ∨ weight labels v = 1261 ∨
      weight labels v = 1587 ∨ weight labels v = 1913 := by decide

def cycleSupport (P : Vertex → Prop) : Prop :=
  (∃ u v w : Vertex, P u ∧ P v ∧ P w ∧ u≠v ∧ u≠w ∧ v≠w) ∧
  (∀ x, P x → ∃ a b, P a ∧ P b ∧ a≠b ∧ adjacent x a ∧ adjacent x b)

theorem core_classify (x : Vertex) (h : x.val<3) : x=0 ∨ x=1 ∨ x=2 := by
  have z : x.val=0 ∨ x.val=1 ∨ x.val=2 := by omega
  exact z.elim (fun h => Or.inl (Fin.ext h)) (fun h =>
    Or.inr (h.elim (fun he => Or.inl (Fin.ext he)) (fun he => Or.inr (Fin.ext he))))

theorem triangle_is_cycle : cycleSupport (fun x => x.val<3) := by
  refine ⟨⟨0,1,2,by decide,by decide,by decide,by decide,by decide,by decide⟩, ?_⟩
  intro x hx
  rcases core_classify x hx with h|h|h <;> subst x
  · exact ⟨1,2,by decide,by decide,by decide,zero_one,zero_two⟩
  · exact ⟨0,2,by decide,by decide,by decide,adj_symm zero_one,one_two⟩
  · exact ⟨0,1,by decide,by decide,by decide,adj_symm zero_two,adj_symm one_two⟩

theorem any_cycle_is_triangle {P : Vertex → Prop} (h : cycleSupport P) :
    ∀ x, P x ↔ x.val<3 := by
  have hc : ∀ x, P x → x.val<3 := by
    intro x hx
    obtain ⟨a,b,_,_,hn,ha,hb⟩ := h.2 x hx
    exact cycle_vertex_core ha hb hn
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := h.1
  intro x
  refine ⟨hc x, fun hx => ?_⟩
  have h1 : u.val < 3 := hc u hu
  have h2 : v.val < 3 := hc v hv
  have h3 : w.val < 3 := hc w hw
  have h4 : u.val ≠ v.val := fun hz => huv (Fin.ext hz)
  have h5 : u.val ≠ w.val := fun hz => huw (Fin.ext hz)
  have h6 : v.val ≠ w.val := fun hz => hvw (Fin.ext hz)
  have he : x.val=u.val ∨ x.val=v.val ∨ x.val=w.val := by omega
  rcases he with he|he|he
  · exact (Fin.ext he : x=u) ▸ hu
  · exact (Fin.ext he : x=v) ▸ hv
  · exact (Fin.ext he : x=w) ▸ hw

theorem exact_four :
    (∀ f, valid f → proper f → ¬ hasThreeCover f) ∧
    ∃ f, valid f ∧ proper f ∧ ∀ v : Vertex,
      weight f v=121 ∨ weight f v=1261 ∨ weight f v=1587 ∨ weight f v=1913 :=
  ⟨fun _ h h' => no_three_cover h h', ⟨labels,labels_valid,labels_proper,four_cover⟩⟩

end AntimagicTriangle
