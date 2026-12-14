import AWGNSingularTags
namespace AwgnCompletion
open AwgnFieldProjection (OriginData IndexedRank finSum finSum_single)
local notation "R" => RatCompletion

theorem tags_origins {m d : Nat} {V : Fin m→Fin d→R} {L} {O : OriginData V L}
    (C : IndexedRank V O) : (singularTags C).map Prod.fst=C.singularOrigins.flatten := by
  have H := congrArg (List.map Prod.fst) (tags_assignment C (fun _=>0))
  rw [assignments_origins] at H
  simpa only [List.map_map,Function.comp_def] using H

theorem tag_group_mass {m d : Nat} {V : Fin m→Fin d→R} {L} {O : OriginData V L}
    (C : IndexedRank V O) (b : Fin C.singularCount) :
    ((singularTags C).map (fun e=>if e.2.1=b then e.2.2 else 0)).foldr (·+·) 0=1 := by
  let h : Fin C.singularCount→R := fun j=>if j=b then 1 else 0
  have H : finSum h=1 := finSum_single (fun _=>1) b
  have E := congrArg (fun L : List (Fin m × R)=>(L.map Prod.snd).foldr (·+·) 0)
    (tags_assignment C h)
  have Rw := (assignments_sum C h).trans H
  rw [←E,List.map_map] at Rw
  have S : (Prod.snd ∘ (fun e : Fin m × (Fin C.singularCount × R)=>(e.1,h e.2.1*e.2.2))) =
      (fun e=>if e.2.1=b then e.2.2 else 0) := by
    funext e
    by_cases hE : e.2.1=b <;> simp [h,hE,AwgnFieldToolkit.zero_mul] <;> grind
  rwa [S] at Rw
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
