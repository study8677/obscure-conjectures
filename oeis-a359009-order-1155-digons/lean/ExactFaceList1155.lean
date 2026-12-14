import ExactCount1155
import N1155FaceList
namespace N1155
open AwgnCompletion IntCap A359Topology Recovery1155

theorem exact_face_list_1155_from_arithmetic (rows : AllShellArithmetic1155) :
    ∃ a : Point RatCompletion, a.normSq=1 ∧ a.cpow 1155=Point.one ∧
      (∀ k,0<k→k<1155→a.cpow k≠Point.one) ∧
      ∃ faces : List PlaneSet, faces.length=2310 ∧ faces.Nodup ∧
        ∀ f, GraphDigon a f ↔ f∈faces := by
  obtain ⟨a,hu,ho,hp,F,inj,hF⟩ := exact_count_1155_from_arithmetic rows
  refine ⟨a,hu,ho,hp,faceTags.map F,by rw [List.length_map,faceTags_length],?_,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    exact faceTags_nodup.imp (fun h q=>h (inj q))
  · intro f
    rw [hF f]
    constructor
    · rintro ⟨⟨i,b⟩,e⟩
      apply List.mem_map.mpr
      refine ⟨(i,b),?_,e⟩
      unfold faceTags
      cases b
      · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
    · intro h
      obtain ⟨i,_,e⟩ := List.mem_map.mp h
      exact ⟨i,e⟩
#print axioms exact_face_list_1155_from_arithmetic
end N1155
