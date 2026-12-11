import AWGNPairTriangleCompactAfterActivation

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 15500000 in
theorem PairTriangleTwoRegularDivergentPacket.covered_activated_lane {m n f b : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : PairTriangleTwoRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : PairTriangleTwoRegularDivergentPacket base ω v L F y Z s K)
    (sp : ∀ t,0<s t) (r q : Fin 2) (rq : r≠q)
    (p : Fin b→Fin 2) (pi : Function.Injective p)
    (H : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
      (pairTriangleGuardSites L r p) (pairTriangleGuardProbes L r p))
    (c : Fin 2→R) (c0 : ∀ i,0≤c i)
    (rep : (P.pk q).weight=0→(P.pk q).val=(fun j=> -(coordinates (fun i=>v (L.D i)) c j)))
    (cover : ∀ a,(∃ j,p j=a) ∨ (P.pk q).weight=0 ∧ 0<c a) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      Nonempty (ZeroMergedBlockCrossPacket (fun t=>P.W (H.σ (σ t))) (fun t=>Z (H.σ (σ t))) P.o
        (fun D=>D∈base) (fun t=>s (H.σ (σ t))) K P.Sa (pairTriangleGuardSites L r p) (fun t=>H.θ (σ t))) := by
  obtain ⟨σ,ss,Ω,x,B,wL,xL,_,xM,xW,xA,xD,pol,guard⟩ := P.compact_after_activation sp r q rq p pi H
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
  have norm D (dg : D∈base) i : dot (P.W0 i) (v D)=0 :=
    geom.2.1 _ dg _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) i
  have x0 : x=(fun _=>0) := by
    apply three_axes_two_guards_full_span P.W0 (fun i=>v (L.A (pairTriangleTail i).1 (pairTriangleTail i).2))
      (fun i=>v (L.D i)) geom.1 L.ei L.dd (fun i j=>norm _ (L.am _ _) i)
      (fun i j=>norm _ (L.dm j) i) (fun i j=>L.eo _ _ j) x xW (fun i=>xA _ _)
    intro i
    rcases cover i with ⟨j,h⟩|⟨wz,cp⟩
    · rw [←h];exact xD j
    · exact polar_guard_blocks_every_positive_coordinate _ c x (P.pk q).val c0 (rep wz) pol (guard wz) i cp
  have Ω1 : Ω=1 := by
    rw [x0] at xM
    have Z : coordSize (fun _ : Fin (n+5)=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
    rwa [Z,AwgnFieldToolkit.add_zero] at xM
  refine ⟨σ,ss,⟨B.toZero (fun j=>?_ )⟩⟩
  have Q := Ω1 ▸ wL
  have F := xL j
  rw [congrFun x0 j] at F
  have M := recovery_limit_when_weight_positive _ _ _ _ (show (0:R)<1 by grind only) Q F
  simpa only [show (0:R)/1=0 by grind only] using M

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
