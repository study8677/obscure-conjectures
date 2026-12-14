import OrderedFieldMovingOrigins

namespace AwgnFieldProjection
noncomputable section
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

theorem IndexedRank.singular_only_origin_partition {m d : Nat} {V : Fin m→Fin d→F} {L}
    {O : OriginData V L} (C : IndexedRank V O) :
    C.singularOrigins.flatten.Perm (C.tailOrigins.flatten++C.anchors) := by
  induction C with
  | nil => exact List.Perm.nil
  | @cons B L ix hx rest K C ih =>
    cases K with
    | regular => exact ih
    | singular V' q hp hm hd hU ht =>
      let P := List.ofFn (fun i=>ix i.succ)
      let ys := C.tailOrigins.flatten
      let zs := C.anchors
      let a := ix 0
      have T : (a::(P++(ys++zs))).Perm ((P++ys)++a::zs) :=
        (by simpa only [List.append_assoc] using (List.perm_middle (a:=a) (l₁:=P++ys) (l₂:=zs)).symm)
      have X := ((ih.append_left P).cons a).trans T
      change (List.ofFn ix++C.singularOrigins.flatten).Perm ((P++ys)++a::zs)
      simpa only [List.ofFn_succ,List.cons_append,P,a] using X

theorem IndexedRank.singular_tail_sources {m d : Nat} {V : Fin m→Fin d→F} {L}
    {O : OriginData V L} (C : IndexedRank V O) :
    ∀ b∈C.singularTails,∃ a∈C.singularBlocks,SubBlock b a := by
  induction C with
  | nil => simp [IndexedRank.singularTails]
  | @cons B L ix hx rest K C ih =>
    cases K with
    | regular => exact ih
    | @singular p U q hp hm hd hu ht =>
      intro b hb
      change b∈(⟨p,fun i=>U i.succ⟩ : VectorBlock F d)::C.singularTails at hb
      rcases List.mem_cons.mp hb with H|H
      · subst b
        exact ⟨⟨p+1,U⟩,List.mem_cons_self,Fin.succ,fun _=>rfl⟩
      · obtain ⟨a,ha,hs⟩ := ih b H
        exact ⟨a,List.mem_cons_of_mem _ ha,hs⟩

theorem IndexedRank.singular_whole_subset {m d : Nat} {V : Fin m→Fin d→F} {L}
    {O : OriginData V L} (C : IndexedRank V O) : C.singularBlocks ⊆ L :=
  fun _ hb=>C.whole_reorder.symm.subset (List.mem_append.mpr (Or.inr hb))

theorem IndexedRank.tail_individual_independent {m d : Nat} {V : Fin m→Fin d→F} {L}
    {O : OriginData V L} (C : IndexedRank V O) :
    ∀ b∈C.singularTails,CoordinateIndependent b.vector :=
  fun b hb=>C.kept_summary.2.2.1 b (C.kept_reorder.symm.subset (List.mem_append.mpr (Or.inr hb)))

theorem IndexedRank.tail_pairwise {m d : Nat} {V : Fin m→Fin d→F} {L}
    {O : OriginData V L} (C : IndexedRank V O) (ho : L.Pairwise orthogBlocks) :
    C.singularTails.Pairwise orthogBlocks :=
  (List.pairwise_append.mp (C.kept_reorder.pairwise (C.kept_orthogonal ho) orthog_blocks_comm)).2.1

structure SingularSeed {m d : Nat} {V : Fin m→Fin d→F} {L}
    {O : OriginData V L} (C : IndexedRank V O) where
  head : VectorBlock F d
  rest : List (VectorBlock F d)
  selected : OriginData V (head::rest)
  free : List (Fin m)
  w : Fin head.count→F
  sumOne : finSum w=1
  dep : ∀ j,coordinates head.vector w j=0
  unique : ∀ c,(∀ j,coordinates head.vector c j=0)→∃ a,∀ i,c i=a*w i
  restIndependent : CoordinateIndependent (gathered rest)
  crossOrthogonal : ∀ i j,dot (head.vector i) (gathered rest j)=0
  selectedCount : countSites (head::rest)=countSites C.singularTails+1
  freeCount : free.length+1=C.singularCount
  noIndexLoss : (selected.flatten++free).Perm C.singularOrigins.flatten
  sources : ∀ b∈head::rest,∃ a∈C.singularBlocks,SubBlock b a

theorem IndexedRank.seed_exists {m d : Nat} {V : Fin m→Fin d→F} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (ho : L.Pairwise orthogBlocks) (h : 0<C.singularCount) : Nonempty (SingularSeed C) := by
  induction C with
  | nil => exact False.elim (Nat.lt_irrefl 0 h)
  | @cons B L ix hx tail K C ih =>
    obtain ⟨hcross,hrest⟩ := List.pairwise_cons.mp ho
    cases K with
    | regular =>
      have H : 0<C.singularCount := by
        simpa only [IndexedRank.singularCount,BlockRank.rankLost,Nat.zero_add] using h
      obtain ⟨v⟩ := ih hrest H
      exact ⟨{
        head := v.head, rest := v.rest, selected := v.selected, free := v.free,
        w := v.w, sumOne := v.sumOne, dep := v.dep, unique := v.unique,
        restIndependent := v.restIndependent, crossOrthogonal := v.crossOrthogonal,
        selectedCount := v.selectedCount,
        freeCount := by simpa only [IndexedRank.singularCount,BlockRank.rankLost,Nat.zero_add] using v.freeCount,
        noIndexLoss := v.noIndexLoss, sources := v.sources }⟩
    | @singular n U q hp hm hd hz ht =>
      let S : VectorBlock F d := ⟨n+1,U⟩
      have hO : ∀ b∈C.singularTails,orthogBlocks S b := by
        intro b hb
        obtain ⟨a,ha,hs⟩ := C.singular_tail_sources b hb
        exact subBlock_orthogonal S a S b (hcross a (C.singular_whole_subset ha)) (subBlock_refl _) hs
      refine ⟨{
        head := S, rest := C.singularTails, selected := .cons ix hx C.tailOrigins,
        free := C.anchors, w := q, sumOne := hm, dep := hd, unique := hz,
        restIndependent := independent_gathered _ C.tail_individual_independent (C.tail_pairwise hrest),
        crossOrthogonal := orthogonal_to_gathered S _ hO,
        selectedCount := ?_, freeCount := ?_, noIndexLoss := ?_, sources := ?_ }⟩
      · change (n+1)+countSites C.singularTails=(n+countSites C.singularTails)+1
        omega
      · change C.anchors.length+1=1+C.singularCount
        have H := C.anchor_count.1
        omega
      · change ((List.ofFn ix++C.tailOrigins.flatten)++C.anchors).Perm
          (List.ofFn ix++C.singularOrigins.flatten)
        rw [List.append_assoc]
        exact C.singular_only_origin_partition.symm.append_left _
      · intro b hb
        rcases List.mem_cons.mp hb with H|H
        · subst b
          exact ⟨S,List.mem_cons_self,subBlock_refl _⟩
        · obtain ⟨a,ha,hs⟩ := C.singular_tail_sources b H
          exact ⟨a,List.mem_cons_of_mem _ ha,hs⟩

end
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
