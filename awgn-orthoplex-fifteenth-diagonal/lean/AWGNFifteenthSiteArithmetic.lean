import Lean

namespace AwgnCompletion

theorem fifteenth_regular_deletion_covers_prior_gaps {d e b : Nat}
    (hd : 2≤d) (hb : 1≤b) (h : 2*d+e+b=15) : 4≤15-b ∧ 15-b≤14 := by omega

theorem fifteenth_rank_seven_site_cases {e b : Nat} (h : 2*7+e+b=15) :
    (e=1 ∧ b=0) ∨ (e=0 ∧ b=1) := by omega

private theorem minimum_pairs_sum (sizes : List Nat) (lo : ∀ n∈sizes,2≤n) :
    2*sizes.length≤sizes.sum := by
  induction sizes with
  | nil => simp
  | cons n l ih =>
    have e := ih (fun j hj=>lo j (List.mem_cons_of_mem _ hj))
    have hn := lo n List.mem_cons_self
    simp only [List.length_cons,List.sum_cons]
    omega

private theorem all_pairs_of_zero_excess (sizes : List Nat) (lo : ∀ n∈sizes,2≤n)
    (eq : sizes.sum=2*sizes.length) : ∀ n∈sizes,n=2 := by
  induction sizes with
  | nil => simp
  | cons n l ih =>
    have lt j (hj : j∈l) := lo j (List.mem_cons_of_mem _ hj)
    have lim := minimum_pairs_sum l lt
    have hn := lo n List.mem_cons_self
    simp only [List.sum_cons,List.length_cons] at eq
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · omega
    · exact ih lt (by omega) j hj

theorem fifteenth_one_excess_is_one_triple (sizes : List Nat) (lo : ∀ n∈sizes,2≤n)
    (eq : sizes.sum=2*sizes.length+1) : ∃ before after : List Nat,
      sizes=before++[3]++after ∧ (∀ n∈before,n=2) ∧ (∀ n∈after,n=2) := by
  induction sizes with
  | nil => simp at eq
  | cons n l ih =>
    have lt j (hj : j∈l) := lo j (List.mem_cons_of_mem _ hj)
    have lim := minimum_pairs_sum l lt
    have hn := lo n List.mem_cons_self
    simp only [List.sum_cons,List.length_cons] at eq
    by_cases np : n=2
    · obtain ⟨before,after,shape,pa,pb⟩ := ih lt (by omega)
      exact ⟨n::before,after,congrArg (List.cons n) shape,(fun j jm=>by
        rcases List.mem_cons.mp jm with rfl|hj
        · exact np
        · exact pa j hj),pb⟩
    · have nt : n=3 := by omega
      exact ⟨[],l,by simp [nt],by simp,all_pairs_of_zero_excess l lt (by omega)⟩

end AwgnCompletion

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
