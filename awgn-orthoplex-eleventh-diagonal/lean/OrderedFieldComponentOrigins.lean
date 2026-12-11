import OrderedFieldCodeComponents

namespace AwgnFieldProjection
noncomputable section
set_option linter.unusedSectionVars false

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

inductive OriginData {m d : Nat} (V : Fin m→Fin d→F) : List (VectorBlock F d)→Type
  | nil : OriginData V []
  | cons {B L} (ix : Fin B.count→Fin m) (hx : ∀ i,B.vector i=V (ix i))
      (tail : OriginData V L) : OriginData V (B::L)

def OriginData.flatten {m d : Nat} {V : Fin m→Fin d→F} {L : List (VectorBlock F d)} :
    OriginData V L→List (Fin m)
  | .nil => []
  | .cons ix _ tail => List.ofFn ix ++ tail.flatten

theorem origin_data_exists {m d : Nat} (V : Fin m→Fin d→F) (L : List (VectorBlock F d))
    (h : ∀ b∈L,∃ ix : Fin b.count→Fin m,∀ i,b.vector i=V (ix i)) :
    Nonempty (OriginData V L) := by
  induction L with
  | nil => exact ⟨.nil⟩
  | cons b L ih =>
    obtain ⟨ix,hx⟩ := h b (by simp)
    obtain ⟨tail⟩ := ih (fun b hb=>h b (by simp [hb]))
    exact ⟨.cons ix hx tail⟩

theorem origin_flatten_length {m d : Nat} {V : Fin m→Fin d→F} {L}
    (O : OriginData V L) : O.flatten.length=countSites L := by
  induction O with
  | nil => rfl
  | cons ix hx tail ih => simp only [OriginData.flatten,List.length_append,List.length_ofFn,countSites,ih]

theorem origin_mem_recovers {m d : Nat} {V : Fin m→Fin d→F} {L}
    (O : OriginData V L) (i : Fin m) (hi : i∈O.flatten) :
    ∃ b∈L,∃ j,b.vector j=V i := by
  induction O with
  | nil => simp [OriginData.flatten] at hi
  | cons ix hx tail ih =>
    rw [OriginData.flatten,List.mem_append,List.mem_ofFn] at hi
    rcases hi with ⟨k,hk⟩ | hi
    · exact ⟨_,by simp,k,(hx k).trans (congrArg V hk)⟩
    · obtain ⟨b,hb,j,hj⟩ := ih hi
      exact ⟨b,by simp [hb],j,hj⟩

theorem nodup_ofFn_injective {α : Type} {n : Nat} (f : Fin n→α)
    (hf : ∀ i j,f i=f j→i=j) : (List.ofFn f).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨j,hj⟩ := List.mem_ofFn.mp h
      exact Fin.succ_ne_zero j (hf j.succ 0 hj)
    · exact ih _ (fun i j h=>Fin.succ_inj.mp (hf i.succ j.succ h))

theorem origin_flatten_nodup {m d : Nat} {V : Fin m→Fin d→F} {L}
    (O : OriginData V L) (hV : ∀ i,dot (V i) (V i)=1)
    (hL : ∀ b∈L,ConnectedUnitBlock b) (ho : L.Pairwise orthogBlocks) :
    O.flatten.Nodup := by
  induction O with
  | nil => simp [OriginData.flatten]
  | @cons B L ix hx tail ih =>
    obtain ⟨hBo,hLo⟩ := List.pairwise_cons.mp ho
    have hB := hL B (by simp)
    rw [OriginData.flatten,List.nodup_append]
    refine ⟨nodup_ofFn_injective ix ?_, ih (fun b hb=>hL b (by simp [hb])) hLo,?_⟩
    · intro i j e
      by_cases H : i=j
      · exact H
      · exfalso
        have W := hB.nonpos i j H
        rw [hx i,hx j,e,hV] at W
        grind
    · intro i hi j hj e
      obtain ⟨u,hu⟩ := List.mem_ofFn.mp hi
      obtain ⟨b,hb,v,hv⟩ := origin_mem_recovers tail j hj
      have H := hBo b hb u v
      rw [hx u,hu,hv,e,hV] at H
      grind

theorem full_index_list_perm {m : Nat} (L : List (Fin m)) (hL : L.length=m)
    (hn : L.Nodup) : L.Perm (List.finRange m) := by
  apply List.perm_iff_count.mpr
  intro i
  have hi : i∈L := by
    by_cases H : i∈L
    · exact H
    · exfalso
      have hC : (i::L).Nodup := List.nodup_cons.mpr ⟨H,hn⟩
      have LL := List.Nodup.length_le_of_subset hC
        (show i::L ⊆ List.finRange m from fun ⦃a⦄ _=>List.mem_finRange a)
      simp only [List.length_cons,List.length_finRange,hL] at LL
      omega
  rw [hn.count,(List.nodup_finRange m).count]
  simp [hi,List.mem_finRange]

theorem gram_components_with_origins {m d k : Nat} (V : Fin m→Fin d→F)
    (hm : m=d+k) (hg : d≤k+3) (hu : ∀ i,dot (V i) (V i)=1)
    (hz : ∀ i j,i≠j→dot (V i) (V j)≤0) :
    ∃ L : List (VectorBlock F d), ∃ O : OriginData V L,
      O.flatten.Perm (List.finRange m) ∧
      (∀ b∈L,ConnectedUnitBlock b) ∧ L.Pairwise orthogBlocks ∧
      (∃ P : KeptResult L,P.singular=k ∨ P.singular=k+1) := by
  obtain ⟨L,hL,hC,ho,hX⟩ := partition_neg_components V hu hz (List.finRange m)
    (List.nodup_finRange m) (fun _ j _ _=>List.mem_finRange j)
  rw [List.length_finRange] at hL
  obtain ⟨O⟩ := origin_data_exists V L (fun b hb=>by
    obtain ⟨ix,_,hix⟩ := hX b hb
    exact ⟨ix,hix⟩)
  have hlen := (origin_flatten_length O).trans hL
  exact ⟨L,O,full_index_list_perm O.flatten hlen (origin_flatten_nodup O hu hC ho),
    hC,ho,three_diagonal_component_count L (hL.trans hm) hg hC ho⟩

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
