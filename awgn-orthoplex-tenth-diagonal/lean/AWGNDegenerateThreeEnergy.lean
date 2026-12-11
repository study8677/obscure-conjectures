import AWGNPhysicalThreeResidualEdges

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates dot_comm dot_coordinates finSum)

theorem physical_three_weighted_residual_edges_nonnegative_lower {d : Nat}
    (x y : Nat→Fin 5→Fin d→R) (T : Nat→R) (α : Nat→Fin 3→R)
    (hα : ∀ t i,0≤α t i) (hm : ∀ t,finSum (α t)=1)
    (q : R) (hq : 0≤q)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    let A := fun t=>coordinates (fun i=>X t (spanThreeIndex i)) (α t)
    (∀ r : Fin 2,RealConverges (fun t=>dot (A t) (X t (twoResidualIndex r))) 0)→
    RealConverges (fun t=>dot (X t (twoResidualIndex 0)) (X t (twoResidualIndex 1))) q→
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      24-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  intro X A hc hh ε hε
  have H1 := limit_add _ _ _ _ (hc 0) (hc 1)
  have H2 := limit_add _ _ _ _ H1 hh
  have ze : (0:R)+0+q=q := by grind
  rw [ze] at H2
  obtain ⟨N,hN⟩ := H2 (ε/8) (by grind)
  refine ⟨N,fun t ht=>?_⟩
  have pick (r : Fin 2) : ∃ i : Fin 3,dot (A t) (X t (twoResidualIndex r))≤
      dot (X t (spanThreeIndex i)) (X t (twoResidualIndex r)) := by
    obtain ⟨i,H⟩ := weighted_finite_average_has_a_maximum (α t)
      (fun i=>dot (X t (spanThreeIndex i)) (X t (twoResidualIndex r))) (by omega) (hα t) (hm t)
    refine ⟨i,?_⟩
    change dot (coordinates (fun i=>X t (spanThreeIndex i)) (α t)) (X t (twoResidualIndex r))≤_
    rw [dot_comm,dot_coordinates]
    have eq : (fun i=>α t i*dot (X t (twoResidualIndex r)) (X t (spanThreeIndex i)))=
        (fun i=>α t i*dot (X t (spanThreeIndex i)) (X t (twoResidualIndex r))) := by
      funext i
      rw [dot_comm (X t (twoResidualIndex r))]
    rwa [eq]
  obtain ⟨i,hi⟩ := pick 0
  obtain ⟨j,hj⟩ := pick 1
  have G := selected_centroid_edge_list_bound_paired_sites φ (T t*T t) (x t) (y t) hφ0 hφ1
    (threeResidualPairList i j) (three_residual_list_orientation i j) (three_residual_list_distinct i j)
  have E k l : dot (X t k) (X t l)=
      (T t*T t)*dot (pairCenter (x t k) (y t k)) (pairCenter (x t l) (y t l)) :=
    scale_center_dot (x t) (y t) (T t) k l
  rw [E] at hi hj
  have W := (hN t ht).2
  dsimp only at W G
  rw [E (twoResidualIndex 0) (twoResidualIndex 1)] at W
  simp only [threeResidualPairList,List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at G
  have len : (0+1+1+1:Nat)=3 := by decide
  try rw [len] at G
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
