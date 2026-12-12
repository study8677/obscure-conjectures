import DegenerateOverlap

namespace A238822Even
open FiniteLists ResidueLift

def exceptionalPart (k : Nat) : List Triple :=
  if k%5=0 then exceptionalRadii (k/5) else []

def exceptionalPenalty (k : Nat) : Nat := if k%5=0 then 12 else 0

theorem exceptional_part_mem {k : Nat} {r : Triple} :
    r∈exceptionalPart k ↔ ∃ m,2*k=10*m ∧ r∈exceptionalRadii m := by
  by_cases h : k%5=0
  · rw [exceptionalPart,ite_eq_left h]
    have w := Nat.mod_add_div k 5
    rw [h,Nat.zero_add] at w
    constructor
    · intro e
      exact ⟨k/5,by omega,e⟩
    · rintro ⟨m,e,H⟩
      have em : m=k/5 := by omega
      exact em ▸ H
  · rw [exceptionalPart,ite_eq_right h]
    constructor
    · intro e
      simp at e
    · rintro ⟨m,e,_⟩
      exact (h (by omega)).elim

theorem exceptional_part_length (k : Nat) :
    (exceptionalPart k).length=exceptionalPenalty k := by
  by_cases h : k%5=0 <;> simp [exceptionalPart,exceptionalPenalty,h,exceptional_length]

theorem exceptional_part_nodup {k : Nat} (hk : 0<k) : (exceptionalPart k).Nodup := by
  by_cases h : k%5=0
  · rw [exceptionalPart,ite_eq_left h]
    exact exceptional_nodup (by omega)
  · simp [exceptionalPart,h]

def foldOnly (k : Nat) : List Triple :=
  (foldedRadii (2*k)).filter (fun r=> !(overlapRadii k).contains r)

def degenerateRadii (k : Nat) : List Triple :=
  (oppositeRadii k++foldOnly k)++exceptionalPart k

def nondegenerateRadii (k : Nat) : List Triple :=
  (rawRadii (2*k)).filter (fun r=> !(degenerateRadii k).contains r)

theorem without_mem {l r : List Triple} {a : Triple} :
    a∈l.filter (fun j=> !(r.contains j)) ↔ a∈l ∧ a∉r := by
  simp

theorem fold_only_mem {k : Nat} {r : Triple} (hk : 0<k) :
    r∈foldOnly k ↔ r∈rawRadii (2*k) ∧ TriFold (2*k) r ∧ ¬Opposite k r := by
  rw [foldOnly,without_mem,folded_mem (by omega : 0<2*k),overlap_mem hk]
  constructor
  · rintro ⟨⟨raw,tri⟩,nh⟩
    exact ⟨raw,tri,fun h=>nh ⟨raw,h,tri⟩⟩
  · rintro ⟨raw,tri,nh⟩
    exact ⟨⟨raw,tri⟩,fun h=>nh h.2.1⟩

theorem degenerate_mem {k : Nat} {r : Triple} (hk : 0<k) :
    r∈degenerateRadii k ↔ r∈rawRadii (2*k) ∧
      (Opposite k r ∨ TriFold (2*k) r ∨ ∃ m,2*k=10*m ∧ r∈exceptionalRadii m) := by
  simp only [degenerateRadii,List.mem_append,opposite_mem hk,fold_only_mem hk,exceptional_part_mem]
  constructor
  · rintro ((p|f)|e)
    · exact ⟨p.1,Or.inl p.2⟩
    · exact ⟨f.1,Or.inr (Or.inl f.2.1)⟩
    · obtain ⟨m,eq,hm⟩ := e
      exact ⟨(exceptional_separate (by omega) eq hm).1,Or.inr (Or.inr ⟨m,eq,hm⟩)⟩
  · rintro ⟨raw,o|tri|exc⟩
    · exact Or.inl (Or.inl ⟨raw,o⟩)
    · by_cases oo : Opposite k r
      · exact Or.inl (Or.inl ⟨raw,oo⟩)
      · exact Or.inl (Or.inr ⟨raw,tri,oo⟩)
    · exact Or.inr exc

theorem degenerate_nodup {k : Nat} (hk : 0<k) : (degenerateRadii k).Nodup := by
  unfold degenerateRadii
  apply append_nodup (append_nodup (opposite_nodup k)
    (filter_nodup (folded_nodup (by omega)) _) _) (exceptional_part_nodup hk)
  · intro r hL hEx
    obtain ⟨m,e,hm⟩ := exceptional_part_mem.mp hEx
    have no := (exceptional_separate (by omega) e hm).2
    rcases List.mem_append.mp hL with ho|hf
    · exact no.1 (opposite_mem hk |>.mp ho).2
    · exact no.2 (fold_only_mem hk |>.mp hf).2.1
  · intro r ho hf
    exact (fold_only_mem hk |>.mp hf).2.2 (opposite_mem hk |>.mp ho).2

theorem fold_only_length {k : Nat} (hk : 0<k) : (foldOnly k).length=12*k-12 := by
  have E := filter_partition (fun p=>(overlapRadii k).contains p) (foldedRadii (2*k))
  have h : ((foldedRadii (2*k)).filter (fun p=>(overlapRadii k).contains p)).length =
      (overlapRadii k).length := by
    apply equal_length (filter_nodup (folded_nodup (by omega)) _) (overlap_nodup hk)
    intro p
    simp only [List.mem_filter,List.contains_iff_mem]
    constructor
    · exact And.right
    · intro hp
      have H := overlap_mem hk |>.mp hp
      exact ⟨(folded_mem (by omega)).mpr ⟨H.1,H.2.2⟩,hp⟩
  rw [h,overlap_length,folded_length (by omega : 0<2*k)] at E
  change 6+(foldOnly k).length=6*(2*k)-6 at E
  omega

theorem degenerate_length {k : Nat} (hk : 0<k) :
    (degenerateRadii k).length=18*k-11+exceptionalPenalty k := by
  simp only [degenerateRadii,List.length_append,opposite_length,fold_only_length hk,exceptional_part_length]
  omega

theorem surviving_radii_length {k : Nat} (hk : 0<k) :
    (nondegenerateRadii k).length=(2*k+1)^3-(18*k-5+exceptionalPenalty k) := by
  have E := filter_partition (fun p=>(degenerateRadii k).contains p) (rawRadii (2*k))
  have h : ((rawRadii (2*k)).filter (fun p=>(degenerateRadii k).contains p)).length =
      (degenerateRadii k).length := by
    apply equal_length (filter_nodup (raw_radii_nodup _) _) (degenerate_nodup hk)
    intro p
    simp only [List.mem_filter,List.contains_iff_mem]
    constructor
    · exact And.right
    · intro hp
      exact ⟨(degenerate_mem hk |>.mp hp).1,hp⟩
  rw [h,degenerate_length hk,raw_radii_length (by omega : 0<2*k)] at E
  change 18*k-11+exceptionalPenalty k+(nondegenerateRadii k).length=(2*k+1)^3-6 at E
  omega

def discreteCatalogue (k : Nat) : List (Nat × Triple) :=
  product (List.range k) (nondegenerateRadii k)

theorem discrete_catalogue_count {k : Nat} (hk : 0<k) :
    (discreteCatalogue k).length=k*((2*k+1)^3-(18*k-5+exceptionalPenalty k)) := by
  rw [discreteCatalogue,product_length,List.length_range,surviving_radii_length hk]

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
