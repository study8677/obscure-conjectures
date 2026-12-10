import OrderedFieldComponentOrigins

namespace AwgnFieldProjection
noncomputable section
set_option linter.unusedSectionVars false

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

inductive BlockRank {d : Nat} : VectorBlock F d→Type where
  | regular (B) (h : CoordinateIndependent B.vector) : BlockRank B
  | singular {m : Nat} (V : Fin (m+1)→Fin d→F) (q : Fin (m+1)→F)
      (hpos : ∀ i,0<q i ∧ 2*q i≤1) (hmass : finSum q=1)
      (hdep : ∀ j,coordinates V q j=0)
      (hunique : ∀ c,(∀ j,coordinates V c j=0) → ∃ a,∀ i,c i=a*q i)
      (htail : CoordinateIndependent (fun (i : Fin m)=>V i.succ)) :
      BlockRank ⟨m+1,V⟩

theorem classify_connected_block {d : Nat} (B : VectorBlock F d) (h : ConnectedUnitBlock B) :
    Nonempty (BlockRank B) := by
  obtain ⟨n,V⟩ := B
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 h.nonempty)
  | succ m =>
    rcases connected_unit_block_has_bounded_dependency V h.unit h.nonpos h.conn with
      hi | ⟨q,hq,hs,hd,hi⟩
    · exact ⟨.regular _ hi⟩
    · refine ⟨.singular V q hq hs hd ?_ hi⟩
      intro c hc
      let G := codeGram V
      exact connected_kernel_unique_of_positive G q c h.nonpos h.conn (fun i=>(hq i).1)
        ((codeGram_kernel_iff V q).mpr hd) ((codeGram_kernel_iff V c).mpr hc) 0

def BlockRank.rankLost {d : Nat} {B : VectorBlock F d} : BlockRank B→Nat
  | .regular _ _ => 0
  | .singular .. => 1

def BlockRank.kept {d : Nat} {B : VectorBlock F d} : BlockRank B→VectorBlock F d
  | .regular B _ => B
  | .singular (m := m) V _ _ _ _ _ _ => ⟨m,fun i=>V i.succ⟩

def BlockRank.keepIx {d : Nat} {B : VectorBlock F d} (C : BlockRank B) :
    Fin C.kept.count→Fin B.count :=
  match C with
  | .regular _ _ => id
  | .singular .. => Fin.succ

theorem BlockRank.keepIx_spec {d : Nat} {B : VectorBlock F d} (C : BlockRank B)
    (i : Fin C.kept.count) : C.kept.vector i=B.vector (C.keepIx i) := by
  cases C <;> rfl

theorem BlockRank.kept_independent {d : Nat} {B : VectorBlock F d} (C : BlockRank B) :
    CoordinateIndependent C.kept.vector := by
  cases C with
  | regular _ h => exact h
  | singular _ _ _ _ _ _ htail => exact htail

theorem BlockRank.count_rankLost {d : Nat} {B : VectorBlock F d} (C : BlockRank B) :
    C.kept.count+C.rankLost=B.count := by
  cases C <;> rfl

theorem BlockRank.rankLost_le_size {d : Nat} {B : VectorBlock F d} (C : BlockRank B) :
    2*C.rankLost≤B.count := by
  cases C with
  | regular => exact Nat.zero_le _
  | @singular m V q hpos hmass =>
    cases m with
    | zero =>
      rw [finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero] at hmass
      have H := (hpos 0).2
      rw [hmass] at H
      exfalso
      grind
    | succ m => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))

inductive IndexedRank {m d : Nat} (V : Fin m→Fin d→F) :
    {L : List (VectorBlock F d)} → OriginData V L→Type where
  | nil : IndexedRank V .nil
  | cons {B L} {ix : Fin B.count→Fin m} {hx : ∀ i,B.vector i=V (ix i)}
      {tail : OriginData V L} (C : BlockRank B) (rest : IndexedRank V tail) :
      IndexedRank V (.cons ix hx tail)

theorem rank_origins_exists {m d : Nat} {V : Fin m→Fin d→F} {L}
    (O : OriginData V L) (hL : ∀ B∈L,ConnectedUnitBlock B) :
    Nonempty (IndexedRank V O) := by
  induction O with
  | nil => exact ⟨.nil⟩
  | @cons B L ix hx tail ih =>
    obtain ⟨C⟩ := classify_connected_block B (hL B (by simp))
    obtain ⟨rest⟩ := ih (fun B hB=>hL B (by simp [hB]))
    exact ⟨.cons C rest⟩

def IndexedRank.singularCount {m d : Nat} {V : Fin m→Fin d→F} {L} {O : OriginData V L} :
    IndexedRank V O→Nat
  | .nil => 0
  | .cons C rest => C.rankLost+rest.singularCount

def IndexedRank.keptBlocks {m d : Nat} {V : Fin m→Fin d→F} {L} {O : OriginData V L} :
    IndexedRank V O→List (VectorBlock F d)
  | .nil => []
  | .cons C rest => C.kept::rest.keptBlocks

def IndexedRank.keptOrigins {m d : Nat} {V : Fin m→Fin d→F} {L} {O : OriginData V L}
    (C : IndexedRank V O) : OriginData V C.keptBlocks :=
  match C with
  | .nil => .nil
  | .cons (ix := ix) (hx := hx) C rest =>
    .cons (fun i=>ix (C.keepIx i)) (fun i=>(C.keepIx_spec i).trans (hx _)) rest.keptOrigins

theorem IndexedRank.kept_summary {m d : Nat} {V : Fin m→Fin d→F} {L} {O : OriginData V L}
    (C : IndexedRank V O) :
    countSites C.keptBlocks+C.singularCount=countSites L ∧ 2*C.singularCount≤countSites L ∧
    (∀ b∈C.keptBlocks,CoordinateIndependent b.vector) ∧
    (∀ b∈C.keptBlocks,∃ a∈L,SubBlock b a) := by
  induction C with
  | nil => exact ⟨rfl,Nat.zero_le _,by simp [IndexedRank.keptBlocks],by simp [IndexedRank.keptBlocks]⟩
  | @cons B L ix hx tail K C ih =>
    obtain ⟨hc,hs,hi,hm⟩ := ih
    have H := K.count_rankLost
    have S := K.rankLost_le_size
    refine ⟨?_,?_,?_,?_⟩
    · simp only [IndexedRank.keptBlocks,IndexedRank.singularCount,countSites]
      omega
    · simp only [IndexedRank.singularCount,countSites]
      omega
    · intro b hb
      rcases List.mem_cons.mp hb with e | t
      · subst b
        exact K.kept_independent
      · exact hi b t
    · intro b hb
      rcases List.mem_cons.mp hb with e | t
      · subst b
        exact ⟨B,by simp,K.keepIx,K.keepIx_spec⟩
      · obtain ⟨a,ha,H⟩ := hm b t
        exact ⟨a,by simp [ha],H⟩

theorem IndexedRank.kept_orthogonal {m d : Nat} {V : Fin m→Fin d→F} {L} {O : OriginData V L}
    (C : IndexedRank V O) (ho : L.Pairwise orthogBlocks) :
    C.keptBlocks.Pairwise orthogBlocks := by
  induction C with
  | nil => exact List.Pairwise.nil
  | @cons B L ix hx tail K C ih =>
    obtain ⟨o,ho'⟩ := List.pairwise_cons.mp ho
    refine List.pairwise_cons.mpr ⟨fun b hb=>?_,ih ho'⟩
    obtain ⟨a,ha,H⟩ := C.kept_summary.2.2.2 b hb
    exact subBlock_orthogonal B a K.kept b (o a ha) ⟨K.keepIx,K.keepIx_spec⟩ H

theorem IndexedRank.exact_branch {m d k : Nat} {V : Fin m→Fin d→F}
    {L} {O : OriginData V L} (C : IndexedRank V O)
    (hc : countSites L=d+k) (hg : d≤k+3) (ho : L.Pairwise orthogBlocks) :
    C.singularCount=k ∨ C.singularCount=k+1 := by
  obtain ⟨H,S,hi,_⟩ := C.kept_summary
  have W := pairwise_orthogonal_blocks_dimension C.keptBlocks hi (C.kept_orthogonal ho)
  omega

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
