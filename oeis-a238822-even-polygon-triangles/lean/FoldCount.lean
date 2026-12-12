import FiniteLists
import ThirdRadiusShape
import RawCount

namespace A238822Even
open FiniteLists ResidueLift

def foldIndices (n : Nat) : List Nat :=
  (List.range' 1 (n-1) ++ List.range' (n+1) (n-1)) ++ List.range' (2*n+1) (n-1)

def foldBlock (n a : Nat) : List Triple :=
  [(a,foldLeft n a,foldRight n a),(a,foldRight n a,foldLeft n a)]

def foldedRadii (n : Nat) : List Triple := (foldIndices n).flatMap (foldBlock n)

private theorem mem_range_unit {s m j : Nat} : j∈List.range' s m ↔ s≤j ∧ j<s+m := by
  rw [List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨i,iB,rfl⟩
    omega
  · rintro ⟨j0,jB⟩
    exact ⟨j-s,by omega,by omega⟩

theorem fold_index_mem {n a : Nat} (n0 : 0<n) :
    a∈foldIndices n ↔ 0<a ∧ a<3*n ∧ a≠n ∧ a≠2*n := by
  simp only [foldIndices,List.mem_append,mem_range_unit]
  omega

theorem fold_indices_nodup (n : Nat) : (foldIndices n).Nodup := by
  unfold foldIndices
  apply append_nodup (append_nodup (List.nodup_range' 1) (List.nodup_range' 1) _) (List.nodup_range' 1)
  · intro a hm hn
    have B := mem_range_unit.mp hn
    rcases List.mem_append.mp hm with hh|hh
    · have C := mem_range_unit.mp hh
      omega
    · have C := mem_range_unit.mp hh
      omega
  · intro a h1 h2
    have A := mem_range_unit.mp h1
    have B := mem_range_unit.mp h2
    omega

private theorem fold_block_nodup {n a : Nat} (n0 : 0<n) (hm : a∈foldIndices n) :
    (foldBlock n a).Nodup := by
  have H := (fold_index_mem n0).mp hm
  have ne := (folded_count_conditions H.1 H.2.1 H.2.2.1 H.2.2.2).2.2.2
  simp [foldBlock,ne,Ne.symm ne]

theorem folded_nodup {n : Nat} (n0 : 0<n) : (foldedRadii n).Nodup := by
  change List.Pairwise (fun a b=>a≠b) ((foldIndices n).flatMap (foldBlock n))
  rw [List.pairwise_flatMap]
  refine ⟨fun a H=>fold_block_nodup n0 H,(fold_indices_nodup n).imp ?_⟩
  intro a b ne r hr s hs e
  have pa : r.1=a := by
    simp only [foldBlock,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> rfl
  have pb : s.1=b := by
    simp only [foldBlock,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl <;> rfl
  exact ne (pa.symm.trans ((congrArg Prod.fst e).trans pb))

private theorem fold_blocks_length (n : Nat) (l : List Nat) :
    (l.flatMap (foldBlock n)).length=2*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,foldBlock,List.length_nil]
    rw [ih]; omega

theorem folded_length {n : Nat} (n0 : 0<n) : (foldedRadii n).length=6*n-6 := by
  rw [foldedRadii,fold_blocks_length]
  simp only [foldIndices,List.length_append,List.length_range']
  omega

theorem folded_mem {n : Nat} {r : Triple} (n0 : 0<n) :
    r∈foldedRadii n ↔ r∈rawRadii n ∧ TriFold n r := by
  constructor
  · intro h
    obtain ⟨a,ha,hr⟩ := List.mem_flatMap.mp h
    have H := (fold_index_mem n0).mp ha
    obtain ⟨proper,pb,par,_⟩ := folded_count_conditions H.1 H.2.1 H.2.2.1 H.2.2.2
    simp only [foldBlock,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact ⟨raw_radii_mem.mpr ⟨proper,pb,par⟩,⟨H.2.2.1,H.2.2.2,Or.inl ⟨rfl,rfl⟩⟩⟩
    · have A : Proper n (a,foldRight n a,foldLeft n a) := by
        simp only [Proper] at proper ⊢
        omega
      have B : PairBounds n (a,foldRight n a,foldLeft n a) := by
        simp only [PairBounds] at pb ⊢
        omega
      have C : SameParity (a,foldRight n a,foldLeft n a) := by
        simp only [SameParity] at par ⊢
        omega
      exact ⟨raw_radii_mem.mpr ⟨A,B,C⟩,⟨H.2.2.1,H.2.2.2,Or.inr ⟨rfl,rfl⟩⟩⟩
  · rintro ⟨hr,H⟩
    have P := (raw_radii_mem.mp hr).1
    apply List.mem_flatMap.mpr
    refine ⟨r.1,(fold_index_mem n0).mpr ⟨P.1,P.2.1,H.1,H.2.1⟩,?_⟩
    rcases r with ⟨a,b,c⟩
    rcases H.2.2 with ⟨e1,e2⟩|⟨e1,e2⟩
    · change b=foldLeft n a at e1
      change c=foldRight n a at e2
      rw [e1,e2]
      exact List.mem_cons_self
    · change b=foldRight n a at e1
      change c=foldLeft n a at e2
      rw [e1,e2]
      exact List.mem_cons_of_mem _ List.mem_cons_self

end A238822Even

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
