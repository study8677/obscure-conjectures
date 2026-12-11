import AWGNDualThreeBlockFiniteReciprocals
import AWGNPhysicalDualPairNormalizer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)
open AwgnFieldToolkit (le_of_lt div_mul_cancel)

theorem singleton_physical_receiver_rates {d : Nat} (Z : Nat→Fin d→R) (s : Nat→R)
    (sr : RealConverges (fun t=>s t*centroidRawProfile (Z t)) 0) :
    let N := fun t=>centroidRawProfile (Z t)
    let u := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t) 0
    let β : Nat→Fin 1→R := fun _ _=>1
    let PB := fun t=>finSum (fun i=>β t i*N t)
    (∀ t,u t*PB t=1) ∧ RealConverges (fun t=>1/(u t*PB t)) 1 ∧
    (∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0) := by
  intro N u β PB
  have P t : PB t=N t := by
    unfold PB β
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    change (1:R)*N t+0=N t
    grind only
  have U t : u t*N t=1 := compact_weight_profile_mass _ _
  have M t : u t*PB t=1 := by rw [P,U]
  refine ⟨M,?_,fun i=>?_⟩
  · have E : (fun t=>1/(u t*PB t))=(fun _=>(1:R)) := by
      funext t;rw [M];grind only
    rw [E]
    exact limit_const 1
  · have E : (fun t=>s t/(u t*β t i))=(fun t=>s t*N t) := by
      funext t
      have up t : 0<u t := compact_weight_positive _ _
      have D := div_mul_cancel (a:=s t) (show u t≠0 by have H:=up t;grind only)
      have S := congrArg (fun x:R=>x*N t) D
      dsimp [β]
      have A := U t
      grind only
    rwa [E]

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
