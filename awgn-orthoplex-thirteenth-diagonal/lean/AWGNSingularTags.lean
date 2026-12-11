import AWGNIndexedSimplexWeights

namespace AwgnCompletion
open AwgnFieldProjection (OriginData IndexedRank)
local notation "R" => RatCompletion

noncomputable def singularTags {m d : Nat} {V : Fin m→Fin d→R} {L} {O : OriginData V L} :
    (C : IndexedRank V O)→List (Fin m × (Fin C.singularCount × R))
  | .nil => []
  | .cons (.regular ..) tail =>
    (singularTags tail).map (fun e=>(e.1,(Fin.cast (Nat.zero_add _).symm e.2.1,e.2.2)))
  | .cons (ix := ix) (.singular _ q _ _ _ _ _) tail =>
    List.ofFn (fun i=>(ix i,((0:Fin (1+tail.singularCount)),q i))) ++
      (singularTags tail).map (fun e=>(e.1,(Fin.natAdd 1 e.2.1,e.2.2)))

theorem tags_assignment {m d : Nat} {V : Fin m→Fin d→R} {L} {O : OriginData V L}
    (C : IndexedRank V O) (h : Fin C.singularCount→R) :
    (singularTags C).map (fun e=>(e.1,h e.2.1*e.2.2))=singularAssignments C h := by
  induction C with
  | nil => rfl
  | cons K tail ih =>
    cases K with
    | regular =>
      simp only [singularTags,List.map_map,Function.comp_def,singularAssignments]
      exact ih (fun i=>h (Fin.cast (Nat.zero_add _).symm i))
    | @singular n U q hp hm hd hu ht =>
      rename_i ix hx
      let H : Fin (1+tail.singularCount)→R := h
      change ((List.ofFn (fun i=>(ix i,(0:Fin (1+tail.singularCount)),q i))) ++
        (singularTags tail).map (fun e=>(e.1,Fin.natAdd 1 e.2.1,e.2.2))).map
          (fun e=>(e.1,H e.2.1*e.2.2)) =
        List.ofFn (fun i=>(ix i,H 0*q i)) ++ singularAssignments tail (fun i=>H (Fin.natAdd 1 i))
      simp only [List.map_append,List.map_ofFn,Function.comp_def,List.map_map]
      rw [←ih (fun i=>H (Fin.natAdd 1 i))]

theorem tags_positive_half {m d : Nat} {V : Fin m→Fin d→R} {L} {O : OriginData V L}
    (C : IndexedRank V O) (e : Fin m × (Fin C.singularCount × R)) (he : e∈singularTags C) :
    0<e.2.2 ∧ 2*e.2.2≤1 := by
  induction C with
  | nil => simp [singularTags] at he
  | cons K tail ih =>
    cases K with
    | regular =>
      rw [singularTags] at he
      obtain ⟨a,ha,E⟩ := List.mem_map.mp he
      rw [←E]
      exact ih _ ha
    | @singular n U q hp hm hd hu ht =>
      rename_i ix hx
      let e' : Fin m × Fin (1+tail.singularCount) × R := e
      have H : e' ∈ (List.ofFn (fun i=>(ix i,(0:Fin (1+tail.singularCount)),q i))) ++
          (singularTags tail).map (fun e=>(e.1,Fin.natAdd 1 e.2.1,e.2.2)) := he
      change 0<e'.2.2 ∧ 2*e'.2.2≤1
      rcases List.mem_append.mp H with h|h
      · obtain ⟨i,E⟩ := List.mem_ofFn.mp h
        rw [←E]
        exact hp i
      · obtain ⟨a,ha,E⟩ := List.mem_map.mp h
        rw [←E]
        exact ih _ ha

theorem simplex_lookup_at_tag {m d : Nat} {V : Fin m→Fin d→R} {L} {O : OriginData V L}
    (C : IndexedRank V O) (hn : C.singularOrigins.flatten.Nodup)
    (e : Fin m × (Fin C.singularCount × R)) (he : e∈singularTags C) (j : Fin C.singularCount) :
    simplexLimitRow C j e.1=blockSimplex e.2.1 j*e.2.2 := by
  let h : Fin C.singularCount→R := fun a=>blockSimplex a j
  let E := singularAssignments C h
  have Eo : (E.map Prod.fst).Nodup := (assignments_origins C h).symm ▸ hn
  have he' : (e.1,h e.2.1*e.2.2)∈E := by
    unfold E
    rw [←tags_assignment C h]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  exact indexed_lookup_exact E Eo _ he'

theorem simplex_cross_weight_at_tags {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (hn : C.singularOrigins.flatten.Nodup)
    (a b : Fin m × (Fin C.singularCount × R))
    (ha : a∈singularTags C) (hb : b∈singularTags C) (hAB : a.2.1≠b.2.1) :
    -AwgnFieldProjection.dot (fun j=>simplexLimitRow C j a.1)
      (fun j=>simplexLimitRow C j b.1) =
      (1/(C.singularCount:R))*a.2.2*b.2.2 := by
  have A : (fun j=>simplexLimitRow C j a.1)=(fun j=>blockSimplex a.2.1 j*a.2.2) :=
    funext (simplex_lookup_at_tag C hn a ha)
  have B : (fun j=>simplexLimitRow C j b.1)=(fun j=>blockSimplex b.2.1 j*b.2.2) :=
    funext (simplex_lookup_at_tag C hn b hb)
  rw [A,B]
  have E : AwgnFieldProjection.dot (fun j=>blockSimplex a.2.1 j*a.2.2)
      (fun j=>blockSimplex b.2.1 j*b.2.2) =
        (a.2.2*b.2.2)*AwgnFieldProjection.dot (blockSimplex a.2.1) (blockSimplex b.2.1) := by
    unfold AwgnFieldProjection.dot
    rw [←AwgnFieldProjection.finSum_scale]
    congr
    funext i
    grind
  rw [E,simplex_cross a.2.1 b.2.1 hAB]
  grind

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
