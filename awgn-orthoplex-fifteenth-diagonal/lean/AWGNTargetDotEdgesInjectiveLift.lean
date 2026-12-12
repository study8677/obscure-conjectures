import AWGNDependentFamilyEnergyFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

theorem target_dot_edges_injective_lift {d a b k : Nat}
    (Raw : Nat→Fin b→Fin d→R) (F : Fin a→Fin b) (Fj : Function.Injective F)
    (edges : HasTargetDotEdges k (fun t i=>Raw t (F i))) :
    HasTargetDotEdges k Raw := by
  classical
  obtain ⟨E,card,ori,ne,v,vl,vs⟩ := edges
  let lift : Fin a×Fin a→Fin b×Fin b := fun e=>(F e.1,F e.2)
  have inj : Function.Injective lift := by
    intro p q h
    exact Prod.ext (Fj (congrArg Prod.fst h)) (Fj (congrArg Prod.snd h))
  let score : Fin b×Fin b→R := fun p=>if h : ∃ e,lift e=p then v (Classical.choose h) else 0
  have sc e : score (lift e)=v e := by
    unfold score
    have H : ∃ p,lift p=lift e := ⟨e,rfl⟩
    rw [dite_eq_left H, inj (Classical.choose_spec H)]
  have oriented : NoMixedOrientation (E.map lift) := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ori
    intro p q _ _ h
    exact ⟨fun he=>h.1 (inj he),fun he=>h.2 (inj (show lift p=lift (q.2,q.1) from he))⟩
  have nn p (pm : p∈E.map lift) : p.1≠p.2 := by
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp pm
    exact fun eq=>ne e em (Fj eq)
  have sl p (pm : p∈E.map lift) : RealConverges (fun t=>dot (Raw t p.1) (Raw t p.2)) (score p) := by
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp pm
    rw [sc]
    exact vl e em
  have eq (P : List (Fin a×Fin a)) : realListSum (P.map lift) score=realListSum P v := by
    induction P with
    | nil => rfl
    | cons e P ih =>
      unfold realListSum at *
      simp only [List.map_cons,List.foldr_cons,sc,ih]
  refine ⟨E.map lift,by simpa only [List.length_map] using card,oriented,nn,score,sl,?_⟩
  rw [eq]
  exact vs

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
