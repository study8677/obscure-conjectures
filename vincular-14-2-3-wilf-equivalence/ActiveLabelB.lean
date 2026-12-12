import ActiveLabelA

namespace LiteralVincular
open VincularFrontier

inductive BShape : List Nat → List Nat → Prop where
  | nil : BShape [] []
  | cons (pre : List Nat) (z : Nat) (w bs : List Nat) :
      pre.Pairwise (·>·) → (∀ x∈pre,x<z) → (∀ x∈w,x<z) → BShape w bs →
      BShape (pre++z::w) ((pre.length+1)::bs)

inductive Aligned {α β : Type} (R : α→β→Prop) : List α → List β → Prop where
  | nil : Aligned R [] []
  | cons {a b as bs} : R a b → Aligned R as bs → Aligned R (a::as) (b::bs)

theorem aligned_append {α β : Type} {R : α→β→Prop} {u u' : List α} {v v' : List β}
    (h : Aligned R u v) (h' : Aligned R u' v') : Aligned R (u++u') (v++v') := by
  induction h with
  | nil => exact h'
  | cons e _ ih => exact .cons e ih

theorem aligned_map {α β γ : Type} (L : List α) (f : α→β) (g : α→γ) (R : β→γ→Prop)
    (H : ∀ x∈L,R (f x) (g x)) : Aligned R (L.map f) (L.map g) := by
  induction L with
  | nil => exact .nil
  | cons x t ih =>
    exact .cons (H x List.mem_cons_self) (ih (fun y hy=>H y (List.mem_cons_of_mem _ hy)))

theorem aligned_length {α β : Type} {R : α→β→Prop} {u : List α} {v : List β}
    (h : Aligned R u v) : u.length=v.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem aligned_flatMap {α β γ δ : Type} {R : α→β→Prop} {S : γ→δ→Prop}
    (f : α→List γ) (g : β→List δ) {u : List α} {v : List β}
    (h : Aligned R u v) (K : ∀ a∈u,∀ b,R a b → Aligned S (f a) (g b)) :
    Aligned S (u.flatMap f) (v.flatMap g) := by
  induction h with
  | nil => exact .nil
  | @cons a b us vs ab h ih =>
    exact aligned_append (K a List.mem_cons_self b ab)
      (ih (fun a ha b ab=>K a (List.mem_cons_of_mem _ ha) b ab))

def rightAux (m : Nat) (done w : List Nat) : List (List Nat) :=
  (allSplits w).map (fun uv=> (done++recordsRight uv.1)++m::uv.2)

theorem rightAux_nil (m : Nat) (done : List Nat) : rightAux m done []=[done++[m]] := by
  simp [rightAux,allSplits,entrySplits,recordsRight]

theorem split_at_block (a w : List Nat) (z : Nat) :
    allSplits (a++z::w)=
      ((List.range (a.length+1)).map (fun d=>(a.take d,a.drop d++z::w)))++
      (allSplits w).map (fun uv=>((a++[z])++uv.1,uv.2)) := by
  rw [allSplits_offsets,allSplits_offsets,
    show (a++z::w).length+1=(a.length+1)+(w.length+1) by simp [List.length_append]; omega,
    List.range_add (n:=a.length+1) (m:=w.length+1),List.map_append,List.map_map,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro d hd
    have dlim : d≤a.length := by have e:=List.mem_range.mp hd; omega
    simp [List.take_append_of_le_length dlim,List.drop_append,show d-a.length=0 by omega]
  · apply List.map_congr_left
    intro d _
    have e : a++z::w=(a++[z])++w := by simp
    rw [Function.comp_apply,Function.comp_apply,e,List.take_append,List.drop_append,
      List.take_of_length_le (by simp),List.drop_eq_nil_of_le (by simp)]
    simp

theorem right_block_prefix (a u w : List Nat) (z : Nat)
    (pre : ∀ x∈a,x<z) (hu : u⊆w) (bound : ∀ x∈w,x<z) :
    recordsRight ((a++[z])++u)=z::recordsRight u := by
  rw [List.append_assoc]
  change recordsRight (a++z::u)=_
  rw [recordsRight_with_dominant_suffix a (z::u) z List.mem_cons_self pre,
    recordsRight,ite_eq_right (show ¬previousGreater z u from by
      rintro ⟨x,hx,lt⟩
      have e := bound x (hu hx)
      omega)]

theorem rightAux_block (m : Nat) (done a w : List Nat) (z : Nat)
    (aSmall : ∀ x∈a,x<z) (wSmall : ∀ x∈w,x<z) :
    rightAux m done (a++z::w)=
      ((List.range (a.length+1)).map
        (fun d=>(done++recordsRight (a.take d))++m::(a.drop d++z::w)))++
      rightAux m (done++[z]) w := by
  rw [rightAux,split_at_block,List.map_append,List.map_map,List.map_map,rightAux]
  congr 1
  apply List.map_congr_left
  intro ⟨u,v⟩ h
  have split : u++v=w := by
    rw [allSplits_offsets] at h
    obtain ⟨d,_,e⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at e
    rw [←e.1,←e.2,List.take_append_drop]
  have hu : u⊆w := fun x hx=>split ▸ List.mem_append.mpr (Or.inl hx)
  simp only [Function.comp_apply]
  rw [right_block_prefix _ _ _ _ aSmall hu wSmall]
  simp [List.append_assoc]

theorem rightAux_aligned (m : Nat) (done w bs : List Nat)
    (wf : BShape w bs) (dec : done.Pairwise (·>·))
    (separate : ∀ x∈done,∀ y∈w,y<x)
    (ltDone : ∀ x∈done,x<m) (ltW : ∀ x∈w,x<m) :
    Aligned BShape (rightAux m done w) (compositionChildrenAux (done.length+1) bs) := by
  induction wf generalizing done with
  | nil =>
    rw [rightAux_nil]
    exact .cons (.cons done m [] [] dec ltDone (by simp) .nil) .nil
  | cons a z w bs d aSmall wSmall tail ih =>
    rw [rightAux_block _ _ _ _ _ aSmall wSmall,compositionChildrenAux]
    apply aligned_append
    · apply aligned_map
      intro j hj
      have jlim : j≤a.length := by have e:=List.mem_range.mp hj; omega
      have H := d.take (i:=j)
      rw [recordsRight_of_descending _ H]
      have preDec : (done++a.take j).Pairwise (·>·) := by
        apply List.pairwise_append.mpr
        refine ⟨dec,H,?_⟩
        intro x hx y hy
        exact separate x hx y (List.mem_append.mpr (Or.inl (List.mem_of_mem_take hy)))
      have preSmall : ∀ x∈done++a.take j,x<m := by
        intro x hx
        exact (List.mem_append.mp hx).elim (ltDone x)
          (fun h=>ltW x (List.mem_append.mpr (Or.inl (List.mem_of_mem_take h))))
      have tailSmall : ∀ x∈a.drop j++z::w,x<m := by
        intro x hx
        exact (List.mem_append.mp hx).elim
          (fun h=>ltW x (List.mem_append.mpr (Or.inl (List.mem_of_mem_drop h))))
          (fun h=>ltW x (List.mem_append.mpr (Or.inr h)))
      have old : BShape (a.drop j++z::w) ((a.length+1-j)::bs) := by
        have k := BShape.cons (a.drop j) z w bs d.drop
          (fun x hx=>aSmall x (List.mem_of_mem_drop hx)) wSmall tail
        rw [List.length_drop,show a.length-j+1=a.length+1-j by omega] at k
        exact k
      have k := BShape.cons (done++a.take j) m (a.drop j++z::w) ((a.length+1-j)::bs)
        preDec preSmall tailSmall old
      rwa [List.length_append,List.length_take,Nat.min_eq_left jlim,
        show done.length+j+1=done.length+1+j by omega] at k
    · have asc : (done++[z]).Pairwise (·>·) := by
        apply List.pairwise_append.mpr
        refine ⟨dec,by simp,?_⟩
        intro x hx y hy
        have e : y=z := by simpa using hy
        subst y
        exact separate x hx z (List.mem_append.mpr (Or.inr List.mem_cons_self))
      have u : ∀ x∈done++[z],∀ y∈w,y<x := by
        intro x hx y hy
        rcases List.mem_append.mp hx with e|e
        · exact separate x e y (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hy)))
        · have j : x=z := by simpa using e
          rw [j]
          exact wSmall y hy
      have lo : ∀ x∈done++[z],x<m := by
        intro x hx
        rcases List.mem_append.mp hx with e|e
        · exact ltDone x e
        · have j : x=z := by simpa using e
          rw [j]
          exact ltW z (List.mem_append.mpr (Or.inr List.mem_cons_self))
      have lw : ∀ x∈w,x<m :=
        fun x hx=>ltW x (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hx)))
      simpa using ih (done++[z]) asc u lo lw

theorem right_children_shape (m : Nat) (w bs : List Nat) (wf : BShape w bs)
    (lo : ∀ x∈w,x<m) :
    Aligned BShape (wordChildren .right m w) (compositionChildren bs) := by
  exact rightAux_aligned m [] w bs wf (by simp) (by simp) (by simp) lo

theorem bWordPool_label_transport (n : Nat) :
    Aligned BShape (activeWordPool .right n) (compositions n) := by
  induction n with
  | zero => exact .cons .nil .nil
  | succ n ih =>
    apply aligned_flatMap _ _ ih
    intro a ha b sh
    exact right_children_shape n a b sh (activeWordPool_bound .right n a ha)

theorem vincular_literal_wilf (n : Nat) :
    (literalPool .left n).length=(literalPool .right n).length := by
  rw [literal_and_active_counts,literal_and_active_counts]
  exact (by simpa using (aWordPool_label_transport n).length_eq : _ = (aGeneration n).length)
    |>.trans ((vincular_projected_counts n).trans (aligned_length (bWordPool_label_transport n)).symm)

end LiteralVincular
