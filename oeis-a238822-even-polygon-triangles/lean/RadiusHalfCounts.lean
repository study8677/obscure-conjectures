import AmbientRootSufficiency

namespace A238822Even.ResidueLift

theorem raw_count_low {M a b c k : Nat} (aB : a<M) (bB : b<M) (cB : c<M) (kB : k<M) :
    (signed (2*M) a b c).count k=[a,b,c].count k := by
  have eA : 2*M-a≠k := by omega
  have eB : 2*M-b≠k := by omega
  have eC : 2*M-c≠k := by omega
  simp only [signed,List.count_cons,List.count_nil,beq_iff_eq,eA,eB,eC,ite_false,Nat.add_zero]

theorem raw_count_high {M a b c k : Nat} (aB : a<M) (bB : b<M) (cB : c<M) (kB : k<M) :
    (signed (2*M) a b c).count (M+k)=[a,b,c].count (M-k) := by
  have eA : a≠M+k := by omega
  have eB : b≠M+k := by omega
  have eC : c≠M+k := by omega
  have fA : 2*M-a=M+k ↔ a=M-k := by omega
  have fB : 2*M-b=M+k ↔ b=M-k := by omega
  have fC : 2*M-c=M+k ↔ c=M-k := by omega
  simp only [signed,List.count_cons,List.count_nil,beq_iff_eq,eA,eB,eC,fA,fB,fC,ite_false,Nat.add_zero]

theorem half_turn_implies_radius_reflection {M a b c : Nat}
    (aB : a<M) (bB : b<M) (cB : c<M)
    (h : Stable (2*M) M (signed (2*M) a b c)) :
    ∀ k, k<M → [a,b,c].count k=[a,b,c].count (M-k) := by
  intro k kB
  have H := h k (by omega)
  rw [Nat.mod_eq_of_lt (show k+M<2*M by omega),Nat.add_comm k M,
    raw_count_low aB bB cB kB,raw_count_high aB bB cB kB] at H
  exact H

end A238822Even.ResidueLift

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
