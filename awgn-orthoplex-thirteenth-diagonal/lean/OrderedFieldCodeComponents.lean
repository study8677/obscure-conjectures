import OrderedFieldComponentCount

namespace AwgnFieldProjection

noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {F : Type} [Lean.Grind.Field F] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [Lean.Grind.OrderedRing F]

theorem walk_append {m : Nat} (G : Fin m→Fin m→F) {a b c : Fin m}
    (H : Walk G a b) (J : Walk G b c) : Walk G a c := by
  induction J with
  | zero => exact H
  | step _ h n ih => exact Walk.step ih h n

theorem walk_reverse {m : Nat} (G : Fin m→Fin m→F)
    (hs : ∀ a b, G a b=G b a) {a b : Fin m} (h : Walk G a b) : Walk G b a := by
  induction h with
  | zero => exact Walk.zero
  | @step i j _ hne hh ih =>
    have hey : G j i<0 := by simpa only [hs j i] using hh
    exact walk_append G (Walk.step Walk.zero (Ne.symm hne) hey) ih

def fromIndices {m d : Nat} (V : Fin m→Fin d→F) (L : List (Fin m)) :
    VectorBlock F d := ⟨L.length, fun i=>V (L.get i)⟩

def closedUnderWalk {m d : Nat} (V : Fin m→Fin d→F) (L : List (Fin m)) : Prop :=
  ∀ i j, i ∈ L → Walk (codeGram V) i j → j ∈ L

theorem listGet_inj {α : Type} (L : List α) (hn : L.Nodup)
    (i j : Fin L.length) (h : L.get i=L.get j) : i=j := by
  apply Fin.ext
  exact (List.Nodup.getElem_inj hn).mp h

theorem walk_restrict {m d : Nat} (V : Fin m→Fin d→F) (L : List (Fin m))
    (hn : L.Nodup) (hc : closedUnderWalk V L)
    (i j : Fin L.length) (h : Walk (codeGram V) (L.get i) (L.get j)) :
    Walk (codeGram (fromIndices V L).vector) i j := by
  have hi : L.get i∈L := List.mem_iff_get.mpr ⟨i,rfl⟩
  have H : ∀ {v}, Walk (codeGram V) (L.get i) v →
      ∀ j : Fin L.length, L.get j=v → Walk (codeGram (fromIndices V L).vector) i j := by
    intro v W
    induction W with
    | zero =>
      intro j e
      have hh := listGet_inj L hn j i e
      subst j
      exact Walk.zero
    | @step a b prev ne edge ih =>
      intro j e
      have Ha := hc (L.get i) a hi prev
      obtain ⟨k,hk⟩ := List.mem_iff_get.mp Ha
      have Hk := ih k hk
      have Hneq : k≠j := by intro hh; subst k; exact ne (hk.symm.trans e)
      have He : codeGram (fromIndices V L).vector k j < 0 := by
        change dot (V (L.get k)) (V (L.get j)) < 0
        rw [hk,e]
        exact edge
      exact Walk.step Hk Hneq He
  exact H h j rfl

theorem length_bifilter {α : Type} (p : α→Bool) (L : List α) :
    (L.filter p).length+(L.filter (fun a=> !(p a))).length=L.length := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [h] <;> omega

theorem nodup_filter {α : Type} (p : α→Bool) (L : List α) (hn : L.Nodup) :
    (L.filter p).Nodup := by
  exact hn.sublist (List.filter_sublist (p:=p) (l:=L))

theorem partition_neg_components {m d : Nat} (V : Fin m→Fin d→F)
    (hu : ∀ i, dot (V i) (V i)=1)
    (hz : ∀ i j, i≠j → dot (V i) (V j)≤0)
    (L : List (Fin m)) (hn : L.Nodup) (hc : closedUnderWalk V L) :
    ∃ raw : List (VectorBlock F d),
      countSites raw=L.length ∧ (∀ b∈raw, ConnectedUnitBlock b) ∧
      raw.Pairwise orthogBlocks ∧
      (∀ b∈raw, ∃ ix : Fin b.count→Fin m,
        (∀ i, ix i∈L) ∧ ∀ i, b.vector i=V (ix i)) := by
  classical
  have H : ∀ n : Nat, ∀ A : List (Fin m), A.length=n → A.Nodup → closedUnderWalk V A →
      ∃ raw : List (VectorBlock F d),
        countSites raw=A.length ∧ (∀ b∈raw, ConnectedUnitBlock b) ∧
        raw.Pairwise orthogBlocks ∧
        (∀ b∈raw, ∃ ix : Fin b.count→Fin m,
          (∀ i,ix i∈A)∧∀ i,b.vector i=V (ix i)) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro A hA hNA hCA
      cases A with
      | nil =>
        exact ⟨[],rfl,by simp,List.Pairwise.nil,by simp⟩
      | cons r xs =>
        let p := fun i=>decide (Walk (codeGram V) r i)
        let C := (r::xs).filter p
        let D := (r::xs).filter (fun i=> !(p i))
        have Cpair : ∀ i, i∈C ↔ i∈r::xs ∧ Walk (codeGram V) r i := by
          intro i
          simp [C,p,List.mem_filter]
        have Dpair : ∀ i, i∈D ↔ i∈r::xs ∧ ¬Walk (codeGram V) r i := by
          intro i
          simp [D,p,List.mem_filter]
        have hrC : r∈C := (Cpair r).mpr ⟨by simp,Walk.zero⟩
        have Clen : 0<C.length := by
          cases h : C with
          | nil => rw [h] at hrC; simp at hrC
          | cons a b => simp
        have E : C.length+D.length=(r::xs).length := length_bifilter p _
        have hlen : D.length<n := by omega
        have DC : closedUnderWalk V D := by
          intro i j hi wij
          obtain ⟨iA,hri⟩ := (Dpair i).mp hi
          have jA := hCA i j iA wij
          refine (Dpair j).mpr ⟨jA,?_⟩
          intro H1
          exact hri (walk_append _ H1 (walk_reverse _ (codeGram_symm V) wij))
        have CC : closedUnderWalk V C := by
          intro i j hi wij
          obtain ⟨iA,hri⟩ := (Cpair i).mp hi
          exact (Cpair j).mpr ⟨hCA i j iA wij,walk_append _ hri wij⟩
        have Cnodup : C.Nodup := nodup_filter p _ hNA
        have Dnodup : D.Nodup := nodup_filter _ _ hNA
        obtain ⟨R,hR,HR,Rpair,Rsub⟩ := ih D.length hlen D rfl Dnodup DC
        let B := fromIndices V C
        have Bcert : ConnectedUnitBlock B := by
          refine ⟨Clen,fun i=>hu (C.get i),?_,?_⟩
          · intro i j ne
            apply hz
            intro H
            exact ne (listGet_inj C Cnodup i j H)
          · intro i j
            have wi := ((Cpair _).mp (List.mem_iff_get.mpr ⟨i,rfl⟩)).2
            have wj := ((Cpair _).mp (List.mem_iff_get.mpr ⟨j,rfl⟩)).2
            have w := walk_append _ (walk_reverse _ (codeGram_symm V) wi) wj
            exact walk_restrict V C Cnodup CC i j w
        refine ⟨B::R,?_,?_,?_,?_⟩
        · change C.length+countSites R=(r::xs).length
          rw [hR,E]
        · intro b hb
          rcases List.mem_cons.mp hb with e|he
          · subst b;exact Bcert
          · exact HR b he
        · rw [List.pairwise_cons]
          refine ⟨?_,Rpair⟩
          intro b hb i j
          obtain ⟨ix,ixD,ixV⟩ := Rsub b hb
          change dot (V (C.get i)) (b.vector j)=0
          rw [ixV]
          have hc := (Cpair _).mp (List.mem_iff_get.mpr ⟨i,rfl⟩)
          have hd := (Dpair _).mp (ixD j)
          have ne : C.get i ≠ ix j := fun e=>hd.2 (e ▸ hc.2)
          have hp := hz _ _ ne
          by_cases hneg : dot (V (C.get i)) (V (ix j)) < 0
          · exact False.elim (hd.2 (Walk.step hc.2 ne hneg))
          · grind
        · intro b hb
          rcases List.mem_cons.mp hb with e|he
          · subst b
            exact ⟨C.get,fun i=>((Cpair _).mp (List.mem_iff_get.mpr ⟨i,rfl⟩)).1,fun _=>rfl⟩
          · obtain ⟨ix,ixD,ixV⟩ := Rsub b he
            exact ⟨ix,fun i=>((Dpair _).mp (ixD i)).1,ixV⟩
  exact H L.length L rfl hn hc

theorem gram_limit_component_count {m d k : Nat} (V : Fin m→Fin d→F)
    (hm : m=d+k) (hg : d≤k+3) (hu : ∀ i, dot (V i) (V i)=1)
    (hz : ∀ i j, i≠j → dot (V i) (V j)≤0) :
    ∃ L : List (VectorBlock F d), countSites L=m ∧
      (∀ b∈L, ConnectedUnitBlock b) ∧ L.Pairwise orthogBlocks ∧
      (∃ P : KeptResult L, P.singular=k ∨ P.singular=k+1) := by
  obtain ⟨L,hL,hC,ho,_⟩ := partition_neg_components V hu hz (List.finRange m)
    (List.nodup_finRange m) (fun _ j _ _=>List.mem_finRange j)
  rw [List.length_finRange] at hL
  exact ⟨L,hL,hC,ho,three_diagonal_component_count L (hL.trans hm) hg hC ho⟩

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
