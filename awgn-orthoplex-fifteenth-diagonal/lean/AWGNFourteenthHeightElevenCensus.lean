import AWGNFourteenthAfterHeightTwelveTriangle

namespace AwgnFieldProjection
open AwgnCompletion
local notation "R" => RatCompletion

theorem singular_components_two_site_excess_seven {d : Nat} (B : List (VectorBlock R d))
    (lb : ∀ b∈B,2≤b.count) (sum : countSites B=2*B.length+2) :
    (∃ P X Q,B=P++X::Q ∧ X.count=4 ∧ ∀ x∈P++Q,x.count=2) ∨
    (∃ P X Q Y S,B=P++X::(Q++Y::S) ∧ X.count=3 ∧ Y.count=3 ∧
      ∀ x∈P++Q++S,x.count=2) := by
  induction B with
  | nil => simp [countSites] at sum
  | cons x xs ih =>
    have lo := lb x (by simp)
    have rest : ∀ y∈xs,2≤y.count := fun _ h=>lb _ (List.mem_cons_of_mem _ h)
    have bound := count_sites_constant_lower xs rest
    simp only [countSites,List.length_cons] at sum
    rcases (show x.count=2 ∨ x.count=3 ∨ x.count=4 by omega) with e|e|e
    · rcases ih rest (by omega) with ⟨P,X,Q,H,HX,Hp⟩|⟨P,X,Q,Y,S,H,HX,HY,Hp⟩
      · exact Or.inl ⟨x::P,X,Q,by simp [H],HX,by intro y hy;rcases List.mem_cons.mp hy with rfl|h;exact e;exact Hp y h⟩
      · exact Or.inr ⟨x::P,X,Q,Y,S,by simp [H],HX,HY,by intro y hy;rcases List.mem_cons.mp hy with rfl|h;exact e;exact Hp y h⟩
    · obtain ⟨P,Y,Q,H,HY,Hp⟩ := count_sites_constant_one_extra xs rest (by omega)
      exact Or.inr ⟨[],x,P,Y,Q,by simp [H],e,HY,by simpa using Hp⟩
    · exact Or.inl ⟨[],x,xs,by simp,e,by
        simpa using count_sites_constant_eq xs rest (by omega)⟩

theorem rank_seven_height_eleven_nonspanning_inventory {m : Nat} {V : Fin m→Fin 7→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (sites : countSites L=m) (hm : m=11)
    (hp : ∀ b∈L,0<b.count) (ho : L.Pairwise orthogBlocks)
    (nsp : ¬(C.regularBlocks=[] ∧ C.singularBlocks.length+7=m ∧ 8≤m)) :
    (C.singularCount=5 ∧
      ((countSites C.regularBlocks=1 ∧ ∀ b∈C.singularBlocks,b.count=2) ∨
       (C.regularBlocks=[] ∧ ∃ P B Q,C.singularBlocks=P++B::Q ∧ B.count=3 ∧
         ∀ b∈P++Q,b.count=2))) ∨
    (C.singularCount=4 ∧
      ((countSites C.regularBlocks=3 ∧ ∀ b∈C.singularBlocks,b.count=2) ∨
       (countSites C.regularBlocks=2 ∧ ∃ P B Q,C.singularBlocks=P++B::Q ∧ B.count=3 ∧
         ∀ b∈P++Q,b.count=2) ∨
       (countSites C.regularBlocks=1 ∧
         ((∃ P X Q,C.singularBlocks=P++X::Q ∧ X.count=4 ∧ ∀ b∈P++Q,b.count=2) ∨
          (∃ P X Q Y S,C.singularBlocks=P++X::(Q++Y::S) ∧ X.count=3 ∧ Y.count=3 ∧
            ∀ b∈P++Q++S,b.count=2))))) := by
  obtain ⟨rr,minSites,hi,_⟩ := C.kept_summary
  have kept := pairwise_orthogonal_blocks_dimension C.keptBlocks hi (C.kept_orthogonal ho)
  have ls := C.anchor_count.2
  rcases (show C.singularCount=5 ∨ C.singularCount=4 by omega) with e|e
  · exact Or.inl ⟨e,fifth_rank_single_extra C (by omega) hp⟩
  · have split := C.split_cardinalities.2
    have lo := singular_block_at_least_two C
    have n := count_sites_constant_lower C.singularBlocks lo
    have rb b (bm : b∈C.regularBlocks) : 0<b.count :=
      hp b (C.whole_reorder.symm.subset (List.mem_append_left _ bm))
    have nz : countSites C.regularBlocks≠0 := by
      intro z
      exact nsp ⟨regular_empty_of_zero_sites C.regularBlocks rb z,by omega,by omega⟩
    refine Or.inr ⟨e,?_⟩
    rcases (show countSites C.regularBlocks=3 ∨ countSites C.regularBlocks=2 ∨
      countSites C.regularBlocks=1 by omega) with r|r|r
    · exact Or.inl ⟨r,count_sites_constant_eq C.singularBlocks lo (by omega)⟩
    · exact Or.inr (Or.inl ⟨r,count_sites_constant_one_extra C.singularBlocks lo (by omega)⟩)
    · exact Or.inr (Or.inr ⟨r,singular_components_two_site_excess_seven C.singularBlocks lo (by omega)⟩)

end AwgnFieldProjection

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
