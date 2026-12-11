import AWGNSimplexRegularFirstHistoryFive
import AWGNPhysicalCenteredSimplexPacketSevenResidual
import AWGNSimplexCoveringPairAdapterSevenResidual
import AWGNPhysicalMixedFrameLimitGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 12500000 in
theorem pair_guard_activation_history_seven {m n : Nat}
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin 2→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (D : CentroidBlock m) (dg : good D) (da : ∀ i,D≠A i)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R) (dz : ω D=0)
    (p : PairCoveringCompactOnUniversalResidual W W0 Z o good A s K S v id)
    (wz : p.weight=0) (c : R) (cp : 0<c) (op : ∀ j,v (A 1) j= -(c*v (A 0) j))
    (ap : 0<dot (v (A 0)) (v (A 0))) (dp : 0<dot (v D) (v D))
    (dA : dot (v (A 0)) (v D)=0)
    (beta0 : R) (betap : 0<beta0) (anti : ∀ j,p.val j= -(beta0*v D j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    Nonempty (ActivatedSimplexGuards W Z o good s K H Q S G fr (appendReservedOwner A D)
      (joinVectors (fun _ : Fin 1=>v (A 1)) (fun _ : Fin 1=>v D))) := by
  intro inv iw iv
  let pc := simplex_covering_from_opposite_pair_sevenResidual p c op
  obtain ⟨rates⟩ := physical_divergent_pair_centered_rates_sevenResidual W W0 WL Z o good A ag s K H Q S G fr
    v p wz c cp op ap (fun i=>iv _ (ag i))
  have geo := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have norm D (dg : good D) i : dot (W0 i) (v D)=0 := geo.2.1 _ dg _ _
    (fun t=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (iv D dg) i
  let E := joinVectors (fun _ : Fin 1=>v (A 1)) (fun _ : Fin 1=>v D)
  have r1 : v (A 1)=(fun j=>(-c)*v (A 0) j) := by funext j;rw [op];grind only
  have ap1 : 0<dot (v (A 1)) (v (A 1)) := by
    rw [r1,dot_scale_left_real,dot_scale_right_real]
    have H := AwgnFieldToolkit.mul_pos cp (AwgnFieldToolkit.mul_pos cp ap)
    grind only
  have de : dot (v (A 1)) (v D)=0 := by rw [r1,dot_scale_left_real,dA,AwgnFieldToolkit.mul_zero]
  have ei : AwgnFieldProjection.CoordinateIndependent E :=
    AwgnFieldProjection.independent_orthogonal_join _ _ (one_row_independent_of_positive _ ap1)
      (one_row_independent_of_positive _ dp) (fun _ _=>de)
  have ew i j : dot (W0 i) (E j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (E j)=0)
    (fun _=>by simpa only [E,joinVectors,Fin.addCases_left] using norm _ (ag 1) i)
    (fun _=>by simpa only [E,joinVectors,Fin.addCases_right] using norm _ dg i) j
  have hc : pc.val=(fun j=> -(coordinates (fun _ : Fin 1=>v D) (fun _=>beta0) j)) := by
    funext j
    change p.val j=_
    rw [anti j]
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  exact physical_simplex_first_regular_activation W W0 geo.1 WL Z o good s K H Q S G fr K0 sp
    A (fun _ : Fin 1=>D) ag (fun _=>dg) (append_reserved_owner_injective _ _ ai (fun i=>Ne.symm (da i)))
    v pc wz rates 0 (fun _ : Fin 1=>1) (fun _=>beta0) (fun _=>betap) hc ei ew
    (fun _ j=>iv D dg j) (fun _=>dz ▸ iw D dg) (fun _=>da)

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
