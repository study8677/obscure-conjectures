import AWGNUpperScale

namespace AwgnCompletion
open AwgnFieldProjection (dot)
local notation "R" => RatCompletion

theorem uniform_all_unit_codes_lower {m d k : Nat}
    (hm : m=d+k) (hk : 1<k) (hd : d≤k+3) (ε : R) (hε : 0<ε) :
    ∃ A:R,0<A ∧ ∀ s:R,A≤s→∀ X : Fin m→Fin d→R,
      (∀ i,dot (X i) (X i)=1)→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy realExp s X := by
  classical
  let K : R := 4*((k:R)*(k:R)-(k:R))
  by_cases good : ∃ A:R,0<A ∧ ∀ s:R,A≤s→∀ X : Fin m→Fin d→R,
      (∀ i,dot (X i) (X i)=1)→K-ε≤orderedTangentEnergy realExp s X
  · exact good
  exfalso
  have bad (n : Nat) : ∃ s:R,((n:R)+1)≤s ∧ ∃ X : Fin m→Fin d→R,
      (∀ i,dot (X i) (X i)=1) ∧ orderedTangentEnergy realExp s X<K-ε := by
    by_cases badN : ∃ s:R,((n:R)+1)≤s ∧ ∃ X : Fin m→Fin d→R,
        (∀ i,dot (X i) (X i)=1) ∧ orderedTangentEnergy realExp s X<K-ε
    · exact badN
    · exfalso
      apply good
      have H := nat_real_nonnegative n
      refine ⟨(n:R)+1,by grind,fun s hs X hX=>?_⟩
      by_cases h : K-ε≤orderedTangentEnergy realExp s X
      · exact h
      · exact False.elim (badN ⟨s,hs,X,hX,by grind⟩)
  let s := fun n=>Classical.choose (bad n)
  have h n := Classical.choose_spec (bad n)
  let X := fun n=>Classical.choose ((h n).2)
  have hX n := Classical.choose_spec ((h n).2)
  have hs n : 0<s n := by
    have J := (h n).1
    have K := nat_real_nonnegative n
    grind
  have hinf : AwgnSphere.TendsPositiveInfinity s := by
    intro M
    obtain ⟨N,hN⟩ := natural_strictly_above_real M
    refine ⟨N,fun n hn=>?_⟩
    have H := nat_real_le hn
    have J := (h n).1
    grind
  obtain ⟨N,hN⟩ := all_unit_sequences_exponential_lower hm hk hd X (fun n=>(hX n).1)
    s hs hinf (ε/2) (by grind)
  have J := hN N (Nat.le_refl N)
  have P := (hX N).2
  grind

theorem square_free_variational_energy_optimum (k g : Nat)
    (hk : 3≤k) (g1 : 1≤g) (g3 : g≤3) (ε : R) (hε : 0<ε) :
    ∃ A:R,0<A ∧ ∀ s:R,A≤s→
      (∀ X : Fin ((k+k)+g)→Fin (k+g)→R,
        (∀ i,dot (X i) (X i)=1)→
        4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy realExp s X) ∧
      (∃ X : Fin ((k+k)+g)→Fin (k+g)→R, (∀ i,dot (X i) (X i)=1) ∧
        orderedTangentEnergy realExp s X≤4*((k:R)*(k:R)-(k:R))+ε) := by
  obtain ⟨A,hA,hLower⟩ := uniform_all_unit_codes_lower (m:=(k+k)+g) (d:=k+g) (k:=k)
    (by omega) (by omega) (by omega) ε hε
  obtain ⟨B,hB,hUpper⟩ := square_free_upper_uniform_budget k g g1 g3 ε hε
  exact ⟨A+B,by grind,fun s h=>⟨hLower s (by grind),hUpper s (by grind)⟩⟩

end AwgnCompletion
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
