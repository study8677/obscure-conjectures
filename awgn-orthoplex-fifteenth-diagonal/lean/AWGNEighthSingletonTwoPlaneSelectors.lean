import AWGNEighthTwoMacroCompactDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)

/-- A divergent exterior singleton supplies a polar half-space for the two
bounded macros and the finite receivers, so only one row is lost. -/
theorem exterior_singleton_two_plane_selector {h k : Nat}
    (W : Fin h→Fin (h+2)→R) (Wi : CoordinateIndependent W)
    (M : Nat→Fin (k+1)→Fin (h+2)→R)
    (z : Fin (k+1)→Fin (h+2)→R) (e : Fin (h+2)→R)
    (zn : ∀ i j,dot (W j) (z i)=0) (en : ∀ j,dot (W j) e=0)
    (ep : 0<dot e e) (pol : ∀ i,dot e (z i)≤0)
    (L : ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (dot (z i) (z j))) :
    HasTargetDotEdges k M := by
  obtain ⟨C,pres,_⟩ := fixed_normal_subspace_dot_compression W Wi
  apply nonacute_from_polar_to_halfspace M (fun i=>C (z i)) (C e)
  · rwa [pres _ _ en]
  · intro i
    simpa only [pres _ _ en] using pol i
  · intro i j hij
    simpa only [pres _ _ (zn i)] using L i j hij

/-- When exactly one macro is bounded and the other macro is not parallel
to the exterior singleton, two polar cuts retain all bounded rows. -/
theorem exterior_singleton_independent_polar_selector {h k : Nat}
    (W : Fin h→Fin (h+2)→R) (Wi : CoordinateIndependent W)
    (M : Nat→Fin k→Fin (h+2)→R)
    (z : Fin k→Fin (h+2)→R) (e : Fin 2→Fin (h+2)→R)
    (zn : ∀ i j,dot (W j) (z i)=0) (en : ∀ i j,dot (W j) (e i)=0)
    (ei : CoordinateIndependent e) (ec : ∀ i j,i≠j→dot (e i) (e j)≤0)
    (pol : ∀ i j,dot (e i) (z j)≤0)
    (L : ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (dot (z i) (z j))) :
    HasTargetDotEdges k M := by
  obtain ⟨C,pres,ind⟩ := fixed_normal_subspace_dot_compression W Wi
  apply two_independent_polar_directions_two_plane M (fun i=>C (z i)) (fun i=>C (e i)) (ind e en ei)
  · intro i j nij
    simpa only [pres _ _ (en i)] using ec i j nij
  · intro i j
    simpa only [pres _ _ (en i)] using pol i j
  · intro i j nij
    simpa only [pres _ _ (zn i)] using L i j nij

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
