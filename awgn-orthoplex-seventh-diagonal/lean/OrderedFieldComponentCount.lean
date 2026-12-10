import OrderedFieldBlockJoin

namespace AwgnFieldProjection

noncomputable section
set_option linter.unusedSectionVars false

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

structure ConnectedUnitBlock {d : Nat} (B : VectorBlock F d) : Prop where
  nonempty : 0<B.count
  unit : ∀ i, dot (B.vector i) (B.vector i)=1
  nonpos : ∀ i j, i≠j → dot (B.vector i) (B.vector j)≤0
  conn : ∀ i j, Walk (codeGram B.vector) i j

def SubBlock {d : Nat} (B A : VectorBlock F d) : Prop :=
  ∃ f : Fin B.count→Fin A.count, ∀ i, B.vector i=A.vector (f i)

theorem subBlock_refl {d : Nat} (A : VectorBlock F d) : SubBlock A A :=
  ⟨id, fun _=>rfl⟩

theorem subBlock_orthogonal {d : Nat} (A B A' B' : VectorBlock F d)
    (h : orthogBlocks A B) (ha : SubBlock A' A) (hb : SubBlock B' B) :
    orthogBlocks A' B' := by
  obtain ⟨fa,Ha⟩ := ha
  obtain ⟨fb,Hb⟩ := hb
  intro i j
  rw [Ha i,Hb j]
  exact h (fa i) (fb j)

theorem kept_from_connected_block {d : Nat} (B : VectorBlock F d)
    (h : ConnectedUnitBlock B) :
    ∃ kept : VectorBlock F d, ∃ r : Nat,
      SubBlock kept B ∧ kept.count+r=B.count ∧ 2*r≤B.count ∧
      CoordinateIndependent kept.vector ∧
      ((r=0 ∧ CoordinateIndependent B.vector) ∨
       (r=1 ∧ ∃ q : Fin B.count→F,
         (∀ i, 0<q i ∧ 2*q i≤1) ∧ finSum q=1 ∧ (∀ j, coordinates B.vector q j=0))) := by
  obtain ⟨length,V⟩ := B
  cases length with
  | zero =>
    exact False.elim (Nat.lt_irrefl 0 h.nonempty)
  | succ m =>
    obtain hI | ⟨q,hq,hs,hd,hind⟩ := connected_unit_block_has_bounded_dependency V h.unit h.nonpos h.conn
    · exact ⟨⟨m+1,V⟩,0,subBlock_refl _,by omega,by omega,hI,Or.inl ⟨rfl,hI⟩⟩
    · have hm : 2≤m+1 := by
        cases m with
        | zero =>
          rw [finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero] at hs
          have H := (hq 0).2
          rw [hs] at H
          exfalso
          grind
        | succ m => omega
      exact ⟨⟨m,fun i=>V i.succ⟩,1,⟨Fin.succ,fun _=>rfl⟩,by rfl,hm,hind,
        Or.inr ⟨rfl,q,hq,hs,hd⟩⟩

structure KeptResult {d : Nat} (L : List (VectorBlock F d)) where
  blocks : List (VectorBlock F d)
  singular : Nat
  subblocks : ∀ b∈blocks, ∃ a∈L, SubBlock b a
  count : countSites blocks+singular=countSites L
  size : 2*singular≤countSites L
  independent : ∀ b∈blocks, CoordinateIndependent b.vector
  orthogonal : blocks.Pairwise orthogBlocks

theorem produce_kept_blocks {d : Nat} (L : List (VectorBlock F d))
    (h : ∀ b∈L, ConnectedUnitBlock b) (ho : L.Pairwise orthogBlocks) :
    Nonempty (KeptResult L) := by
  induction L with
  | nil =>
    exact ⟨{
      blocks := []
      singular := 0
      subblocks := by simp
      count := rfl
      size := by change 0≤0; omega
      independent := by simp
      orthogonal := List.Pairwise.nil }⟩
  | cons a l ih =>
    rw [List.pairwise_cons] at ho
    obtain ⟨b,br,hsub,hcount,hsize,hi,_⟩ := kept_from_connected_block a (h a (by simp))
    obtain ⟨T⟩ := ih (fun B hB=>h B (by simp [hB])) ho.2
    refine ⟨{
      blocks := b::T.blocks
      singular := br+T.singular
      subblocks := ?_
      count := ?_
      size := ?_
      independent := ?_
      orthogonal := ?_ }⟩
    · intro u hu
      rw [List.mem_cons] at hu
      rcases hu with e | he
      · subst u
        exact ⟨a,by simp,hsub⟩
      · obtain ⟨v,hv,hs⟩ := T.subblocks u he
        exact ⟨v,by simp [hv],hs⟩
    · simp only [countSites]
      have H := T.count
      omega
    · simp only [countSites]
      have H := T.size
      omega
    · intro u hu
      rw [List.mem_cons] at hu
      rcases hu with e | he
      · subst u; exact hi
      · exact T.independent u he
    · rw [List.pairwise_cons]
      refine ⟨?_,T.orthogonal⟩
      intro w hw
      obtain ⟨v,hv,hs⟩ := T.subblocks w hw
      exact subBlock_orthogonal a v b w (ho.1 v hv) hsub hs

theorem orthogonal_component_rank_sandwich {d k : Nat} (L : List (VectorBlock F d))
    (hc : countSites L=d+k)
    (h : ∀ b∈L, ConnectedUnitBlock b) (ho : L.Pairwise orthogBlocks) :
    ∃ P : KeptResult L, k≤P.singular ∧ 2*P.singular≤d+k := by
  obtain ⟨P⟩ := produce_kept_blocks L h ho
  have H := pairwise_orthogonal_blocks_dimension P.blocks P.independent P.orthogonal
  have C := P.count
  have S := P.size
  exact ⟨P,by omega,by omega⟩

theorem three_diagonal_component_count {d k : Nat} (L : List (VectorBlock F d))
    (hc : countSites L=d+k) (hg : d≤k+3)
    (h : ∀ b∈L, ConnectedUnitBlock b) (ho : L.Pairwise orthogBlocks) :
    ∃ P : KeptResult L, P.singular=k ∨ P.singular=k+1 := by
  obtain ⟨P,H,S⟩ := orthogonal_component_rank_sandwich L hc h ho
  exact ⟨P,by omega⟩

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
