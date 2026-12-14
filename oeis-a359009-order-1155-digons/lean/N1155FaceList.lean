import N1155Count2310

namespace N1155
open AwgnCompletion IntCap A359Topology

def faceTags : List OrbitTag :=
  ((List.finRange 1155).map (fun i=>(i,false))) ++
  ((List.finRange 1155).map (fun i=>(i,true)))

theorem faceTags_length : faceTags.length=2310 := by
  simp [faceTags]

theorem faceTags_nodup : faceTags.Nodup := by
  have inj (b : Bool) : Function.Injective (fun i : Fin 1155=>(i,b)) :=
    fun _ _ h=>congrArg Prod.fst h
  have nd (b : Bool) : ((List.finRange 1155).map (fun i=>(i,b))).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact (List.nodup_finRange _).imp (fun h q=>h (inj b q))
  apply List.nodup_append.mpr
  refine ⟨nd false,nd true,?_⟩
  intro a ha b hb eq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  exact Bool.false_ne_true (congrArg Prod.snd eq)

theorem exists_list_of_2310_distinct_bounded_digons_1155 :
    ∃ a : Point RatCompletion, a.normSq=1 ∧ a.cpow 1155=Point.one ∧
      (∀ k,0<k→k<1155→a.cpow k≠Point.one) ∧
      ∃ faces : List PlaneSet, faces.length=2310 ∧ faces.Nodup ∧
        ∀ f∈faces, GraphDigon a f := by
  obtain ⟨a,hu,ho,hp,F,inj,hF⟩ := at_least_2310_distinct_bounded_digons_1155
  refine ⟨a,hu,ho,hp,faceTags.map F,by rw [List.length_map,faceTags_length],?_,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    exact faceTags_nodup.imp (fun h q=>h (inj q))
  · intro f hf
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf
    exact hF k

#print axioms exists_list_of_2310_distinct_bounded_digons_1155
end N1155
