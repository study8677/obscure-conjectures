import CutCoordinates

namespace VincularFrontier

def rowCuts (b : List Nat) : List (Nat × Nat) :=
  (retainedCuts b).map (fun p=>(p.1,p.2.length))

theorem rowCuts_offsets (b : List Nat) :
    rowCuts b=(List.range (b.sum+1)).map (fun j=>(prefMax b j,(cutAt b j).2.length)) := by
  unfold rowCuts retainedCuts
  rw [cuts_by_offsets 0,List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply,Nat.zero_add,cutAt_first]

def triangleA (m : Nat) : List (Nat × Nat) :=
  (List.range (m+1)).flatMap (fun j=>(List.range (m-j+1)).map (fun h=>(j,j+h)))
def triangleB (m : Nat) : List (Nat × Nat) :=
  (List.range (m+1)).flatMap (fun k=>(List.range (k+1)).map (fun j=>(j,k)))

theorem triangleA_mem (m j k : Nat) : (j,k)∈triangleA m ↔ j≤k ∧ k≤m := by
  unfold triangleA
  simp only [List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨i,b,hh,c,⟨rfl,e⟩⟩
    omega
  · rintro ⟨e,b⟩
    exact ⟨j,by omega,k-j,by omega,rfl,by omega⟩

theorem triangleB_mem (m j k : Nat) : (j,k)∈triangleB m ↔ j≤k ∧ k≤m := by
  unfold triangleB
  simp only [List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨i,b,hh,c,⟨rfl,rfl⟩⟩
    omega
  · rintro ⟨e,b⟩
    exact ⟨k,by omega,j,by omega,rfl,rfl⟩

theorem flatMap_nodup_pairs {A B : Type} (L : List A) (f : A→List B) (h : L.Nodup)
    (localNd : ∀ a∈L,(f a).Nodup)
    (localEq : ∀ a∈L,∀ b∈L,∀ x∈f a,x∈f b → a=b) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have nd := List.nodup_cons.mp h
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨localNd a (by simp),ih nd.2 (fun b m=>localNd b (by simp [m]))
      (fun b hb c hc x hx hy=>localEq b (by simp [hb]) c (by simp [hc]) x hx hy),?_⟩
    intro x hx y hy e
    subst y
    obtain ⟨b,hm,hz⟩ := List.mem_flatMap.mp hy
    have e := localEq a (by simp) b (by simp [hm]) x hx hz
    exact nd.1 (e.symm ▸ hm)

theorem triangles_perm (m : Nat) : (triangleA m).Perm (triangleB m) := by
  have a : (triangleA m).Nodup := by
    unfold triangleA
    apply flatMap_nodup_pairs _ _ List.nodup_range
    · intro j _
      exact map_nodup_on _ _ List.nodup_range (fun a _ b _ e=>by have q:=(Prod.mk.inj e).2; omega)
    · intro j hj k hk x hx hy
      obtain ⟨a,ha,e⟩ := List.mem_map.mp hx
      obtain ⟨b,hb,g⟩ := List.mem_map.mp hy
      exact (Prod.mk.inj (e.trans g.symm)).1
  have b : (triangleB m).Nodup := by
    unfold triangleB
    apply flatMap_nodup_pairs _ _ List.nodup_range
    · intro k _
      exact map_nodup_on _ _ List.nodup_range (fun a _ b _ e=>(Prod.mk.inj e).1)
    · intro j hj k hk x hx hy
      obtain ⟨a,ha,e⟩ := List.mem_map.mp hx
      obtain ⟨b,hb,g⟩ := List.mem_map.mp hy
      exact (Prod.mk.inj (e.trans g.symm)).2
  exact (List.perm_ext_iff_of_nodup a b).mpr
    (fun ⟨j,k⟩=> (triangleA_mem m j k).trans (triangleB_mem m j k).symm)

def innerRows (b : List Nat) : List (Nat × Nat) :=
  (triangleA b.sum).map (fun (j,k)=>(prefMax (cutAt b j).2 (k-j)+1,(cutAt b k).2.length))

def outerRows (b : List Nat) : List (Nat × Nat) :=
  (List.range (b.sum+1)).flatMap
    (fun j=>(List.range (prefMax b j+1)).map (fun p=>(p,(cutAt b j).2.length+1)))

theorem rowCuts_new (r : Nat) (s : List Nat) :
    rowCuts ((r+1)::s) =
      ((List.range (r+1)).map (fun p=>(p,s.length+1)))++
      (rowCuts s).map (fun (p,q)=>(p+1,q)) := by
  unfold rowCuts retainedCuts
  rw [retainedCutsAux,List.map_append,List.map_map,List.map_map,cuts_by_offsets 1 s,cuts_by_offsets 0 s,
    List.map_map,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply,Nat.zero_add,List.length_cons]
  · apply List.map_congr_left
    intro p _
    change (1+(cutAt s p).1,(cutAt s p).2.length) = (0+(cutAt s p).1+1,(cutAt s p).2.length)
    rw [Nat.zero_add,Nat.add_comm 1]

theorem innerRows_by_later (b : List Nat) :
    (innerRows b).Perm ((List.range (b.sum+1)).flatMap
      (fun k=>(startRows b k).map (fun r=>(r+1,(cutAt b k).2.length)))) := by
  unfold innerRows
  apply ((triangles_perm b.sum).map _).trans
  unfold triangleB startRows
  rw [List.map_flatMap]
  apply List.Perm.of_eq
  apply flatMap_congr_on
  intro k _
  rw [List.map_map,List.map_map]
  rfl

theorem rowCuts_child_pool (b : List Nat) :
    ((compositionChildren b).flatMap rowCuts).Perm (outerRows b++innerRows b) := by
  rw [compositionChildren,shiftedChildren 0 b,cuts_by_offsets 0 b,List.map_map,List.flatMap_map]
  have eq : (List.range (b.sum+1)).flatMap
      (fun k=>rowCuts ((0+(cutAt b k).1+1)::(cutAt b k).2)) =
    (List.range (b.sum+1)).flatMap (fun j=>
      ((List.range (prefMax b j+1)).map (fun p=>(p,(cutAt b j).2.length+1)))++
      ((rowCuts (cutAt b j).2).map (fun (p,q)=>(p+1,q)))) := by
    apply flatMap_congr_on
    intro j _
    simp only [Nat.zero_add,cutAt_first,rowCuts_new]
  have bridge : (List.range (b.sum+1)).flatMap (fun a=>rowCuts (((fun (r,s)=>(r+1)::s) ∘ (fun k=>(0+(cutAt b k).1,(cutAt b k).2))) a)) =
      (List.range (b.sum+1)).flatMap (fun k=>rowCuts ((0+(cutAt b k).1+1)::(cutAt b k).2)) := by
    apply flatMap_congr_on
    intro k _
    rcases e : cutAt b k with ⟨r,s⟩
    simp only [Function.comp_apply,e]
  rw [bridge,eq]
  apply (flatMap_blocks _ _ _).trans
  unfold outerRows innerRows triangleA
  apply List.Perm.of_eq
  congr 1
  rw [List.map_flatMap]
  apply flatMap_congr_on
  intro j hj
  have jb := List.mem_range.mp hj
  rw [rowCuts_offsets,List.map_map,List.map_map,cutAt_mass b j (by omega)]
  apply List.map_congr_left
  intro d hd
  have dt := List.mem_range.mp hd
  change (prefMax (cutAt b j).2 d+1,(cutAt (cutAt b j).2 d).2.length)=
    (prefMax (cutAt b j).2 (j+d-j)+1,(cutAt b (j+d)).2.length)
  rw [cutAt_additional b j d (by omega),show j+d-j=d by omega]

end VincularFrontier
