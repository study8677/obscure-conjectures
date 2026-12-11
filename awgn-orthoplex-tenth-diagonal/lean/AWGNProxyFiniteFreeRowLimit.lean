import AWGNVirtualOwnerScaledDeficits
import AWGNEighthPhysicalTwoPairsExteriorCovering
import AWGNEnlargeOwnerProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg div_mul_cancel)

set_option maxHeartbeats 1400000 in
theorem proxy_receiver_free_row_vanishes {d : Nat}
    (C Q Z W : Nat→Fin d→R) (s u e : Nat→R) (K U E : R) (q z : Fin d→R)
    (_s0 : ∀ t,0≤s t) (up : ∀ t,0<u t) (_e0 : ∀ t,0≤e t)
    (uL : RealConverges u U) (s_u : RealConverges (fun t=>s t/u t) 0) (eL : RealConverges e E)
    (qL : ∀ j,RealConverges (fun t=>u t*Q t j) (q j)) (zL : ∀ j,RealConverges (fun t=>Z t j) (z j))
    (score : RelativeScoreTail (fun t=>dot (C t) (Z t)) (fun t=>dot (Q t) (Z t)) K)
    (axis : ∀ t,realAbs (dot (W t) (Q t))≤s t*e t*(K-dot (C t) (Z t))) :
    RealConverges (fun t=>realAbs (dot (W t) (Q t))) 0 := by
  have T := limit_dot _ _ _ _ qL zL
  have Eq : (fun t=>dot (fun j=>u t*Q t j) (Z t))=(fun t=>u t*dot (Q t) (Z t)) := by
    funext t;rw [dot_scale_left_real]
  rw [Eq] at T
  have L := relative_scaled_deficit_limit _ _ _ _ _ _ score (fun t=>le_of_lt (up t)) uL T
  have lim := limit_mul _ _ _ _ (limit_mul _ _ _ _ s_u L) eL
  rw [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_mul] at lim
  have eq : (fun t=>(s t/u t*(u t*(K-dot (C t) (Z t))))*e t)=
      (fun t=>s t*e t*(K-dot (C t) (Z t))) := by
    funext t
    have H := div_mul_cancel (a:=s t) (show u t≠0 by have H:=up t;grind only)
    grind only
  rw [eq] at lim
  exact scaled_bound_limit_zero _ _ lim (fun t=>(realAbs_bounds _).1) axis

/-- Coverage is needed in addition to knowing the owner of each selected row. -/
theorem exterior_covering_projected_receiver_owned_zero {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (α : Nat→Fin 2→R) (s w : Nat→R)
    (K L : R) (p : Fin d→R) (P : Nat→Fin d→R)
    (E : ExteriorPairCoveringProjectedPacket W Z o good A α s w K L p P) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    (∀ t i,(∃ j,o i=A j)→dot (W t i) (P t)=0) ∧
    (∀ t,orthogonalResidual (W t) (hw t) (P t)=orthogonalResidual (W t) (hw t) (U t)) := by
  intro U
  obtain ⟨r,idx,ro,hi,_,covers,rep⟩ := E.2.2.2.2
  constructor
  · intro t i h
    obtain ⟨j,rfl⟩ := covers i h
    rw [rep]
    exact orthogonal_residual_spec (fun i=>W t (idx i)) (hi t) (U t) j
  · intro t
    rw [rep]
    exact orthogonal_residual_absorbs_source_rows (W t) (hw t) idx _ (hi t) (fun _=>rfl) (U t)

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
