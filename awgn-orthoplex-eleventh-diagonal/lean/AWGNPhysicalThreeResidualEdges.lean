import AWGNListPairedEnergy
import AWGNPairPhysicalMatrix

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates dot_coordinates dot_comm finSum finSum_le finSum_scale)

theorem weighted_finite_average_has_a_maximum {m : Nat} (w u : Fin m→R) (hm : 0<m)
    (h0 : ∀ i,0≤w i) (hw : finSum w=1) :
    ∃ i,finSum (fun j=>w j*u j)≤u i := by
  let L := List.finRange m
  have hL : L≠[] := by
    intro e
    have H : L.length=m := List.length_finRange
    rw [e] at H
    simp only [List.length_nil] at H
    omega
  obtain ⟨p,T,per,hT⟩ := choose_one_maximum u L hL
  have H j : u j≤u p := by
    have jM := per.subset (List.mem_finRange j)
    rcases List.mem_cons.mp jM with e|tail
    · rw [e]
      exact AwgnFieldToolkit.le_refl
    · exact hT j tail
  refine ⟨p,?_⟩
  have W := finSum_le (fun j=>w j*u j) (fun j=>u p*w j) (fun j=>by
    have K := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (H j) (h0 j)
    grind)
  rw [finSum_scale,hw] at W
  grind

def spanThreeIndex (i : Fin 3) : Fin 5 := Fin.castAdd 2 i
def twoResidualIndex (j : Fin 2) : Fin 5 := Fin.natAdd 3 j

theorem span_three_ne_residual (i : Fin 3) (r : Fin 2) :
    spanThreeIndex i≠twoResidualIndex r := by
  intro h
  have H := congrArg (fun i : Fin 5=>i.val) h
  change i.val=3+r.val at H
  omega

theorem residual_indices_ne : twoResidualIndex 0≠twoResidualIndex 1 := by decide

def threeResidualPairList (i j : Fin 3) : List (Fin 5×Fin 5) :=
  [(spanThreeIndex i,twoResidualIndex 0),(spanThreeIndex j,twoResidualIndex 1),
    (twoResidualIndex 0,twoResidualIndex 1)]

theorem three_residual_list_orientation (i j : Fin 3) : NoMixedOrientation (threeResidualPairList i j) := by
  have A := span_three_ne_residual i 0
  have B := span_three_ne_residual i 1
  have C := span_three_ne_residual j 0
  have D := span_three_ne_residual j 1
  have E := residual_indices_ne
  unfold NoMixedOrientation threeResidualPairList
  simp only [List.pairwise_cons,List.Pairwise.nil,List.mem_cons,List.not_mem_nil,or_false]
  grind

theorem three_residual_list_distinct (i j : Fin 3) :
    ∀ e∈threeResidualPairList i j,e.1≠e.2 := by
  intro e H
  simp only [threeResidualPairList,List.mem_cons,List.not_mem_nil,or_false] at H
  rcases H with H|H|H <;> subst e
  · exact span_three_ne_residual i 0
  · exact span_three_ne_residual j 1
  · exact residual_indices_ne

/-- Once both weighted heavy-to-residual scores and the residual-to-residual score
tend to zero, choose three genuine unordered site-block pairs at each scale. -/
theorem physical_three_weighted_residual_edges_lower {d : Nat}
    (x y : Nat→Fin 5→Fin d→R) (T : Nat→R) (α : Nat→Fin 3→R)
    (hα : ∀ t i,0≤α t i) (hm : ∀ t,finSum (α t)=1)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    let A := fun t=>coordinates (fun i=>X t (spanThreeIndex i)) (α t)
    (∀ r : Fin 2,RealConverges (fun t=>dot (A t) (X t (twoResidualIndex r))) 0)→
    RealConverges (fun t=>dot (X t (twoResidualIndex 0)) (X t (twoResidualIndex 1))) 0→
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      24-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  intro X A hc hh ε hε
  have H1 := limit_add _ _ _ _ (hc 0) (hc 1)
  have H2 := limit_add _ _ _ _ H1 hh
  have ze : (0:R)+0+0=0 := by grind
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
