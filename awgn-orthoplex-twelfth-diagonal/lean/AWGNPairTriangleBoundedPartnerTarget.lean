import AWGNPairTriangleBothDivergentTarget
import AWGNSimplexCoveringAsPrepared

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 12500000 in
theorem PairTriangleTwoRegularDivergentPacket.bounded_partner_target {m n f a : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : PairTriangleTwoRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : PairTriangleTwoRegularDivergentPacket base ω v L F y Z s K)
    (sp : ∀ t,0<s t) (q : Fin 2) (qp : 0<(P.pk q).weight)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (A : Fin a→CentroidBlock m) (ap : 0<a) (ag : ∀ i,A i∈base)
    (ba : ∀ i j,L.A q i≠A j) (fg : ∀ i,F i∈base)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠L.A q j)
    (α : Nat→Fin a→R) (α0 : ∀ t i,0≤α t i) (αm : ∀ t,finSum (α t)=1)
    (B : PreparedBlockCrossBudget (fun t=>P.W (σ t)) (fun t=>Z (σ t)) P.o (fun D=>D∈base)
      (fun t=>s (σ t)) K P.Sa A α)
    (x g : Fin (n+5)→R) (g0 : 0≤dot g g)
    (xr : ∃ a:R,0≤a ∧ ∀ j,x j= -(a*g j))
    (br : ∃ a:R,0≤a ∧ ∀ j,(P.pk q).val j= -(a*g j))
    (yr : ∀ i,∃ a:R,0≤a ∧ ∀ j,y i j= -(a*g j))
    (xl : ∀ j,RealConverges (fun t=>orthogonalResidual (fun i=>P.W (σ t) (B.p i)) (B.hp t)
      (coordinates (fun k=>Z (σ t) (A k)) (α t)) j) (x j)) :
    Nonempty (TwoMacroTargetWitness base Z F) := by
  let pc := (P.pk q).rebase σ ss
  let β := fun t=>pc.α t
  let Q := pc.asPrepared (fun t=>sp (σ t))
  let b := fun j=>(P.pk q).val j/(P.pk q).weight
  have bl j : RealConverges (fun t=>orthogonalResidual (fun i=>P.W (σ t) (Q.p i)) (Q.hp t)
      (coordinates (fun k=>Z (σ t) (L.A q k)) (β t)) j) (b j) :=
    recovery_limit_when_weight_positive _ _ _ _ qp pc.weightL (pc.valL j)
  have bp : 0<pairTriangleArity q := by
    refine Fin.cases (motive:=fun q=>0<pairTriangleArity q) (by decide) (fun _=>Nat.zero_lt_succ _) q
  have res := two_prepared_common_ray_targets (fun t=>P.W (σ t)) (fun t=>Z (σ t)) P.o (fun D=>D∈base)
    (fun t=>s (σ t)) K P.Sa (fun t=>sp (σ t)) A (L.A q) F (L.am q) fg ba fa fb α β
    (fun t i=>le_of_lt (pc.ap t i)) pc.am B Q g g0 x b y xr
    (ray_divided_by_positive_scale g (P.pk q).val _ qp br) yr xl bl
    (fun i j=>limit_along_strict_steps _ _ (P.yf i j) σ ss)
  exact ⟨⟨σ,ss,a,pairTriangleArity q,A,L.A q,ap,bp,ag,L.am q,ba,fa,fb,α,β,α0,
    (fun t i=>le_of_lt (pc.ap t i)),αm,pc.am,res⟩⟩

set_option maxHeartbeats 15000000 in
theorem PairTriangleTwoRegularDivergentPacket.full_support_single_target {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : PairTriangleTwoRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : PairTriangleTwoRegularDivergentPacket base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (mass : ∀ B∈base,ω B+coordSize (v B)=1)
    (r q : Fin 2) (rq : r≠q) (rz : (P.pk r).weight=0) (qp : 0<(P.pk q).weight)
    (c : Fin 2→R) (cp : ∀ i,0<c i)
    (rep : (P.pk r).val=(fun j=> -(coordinates (fun i=>v (L.D i)) c j)))
    (bPerp : ∀ a,dot (v (L.D a)) (P.pk q).val=0) (fPerp : ∀ a i,dot (v (L.D a)) (y i)=0)
    (fg : ∀ i,F i∈base) (fa : ∀ i j k,F i≠L.A j k) (df : ∀ a i,L.D a≠F i) :
    Nonempty (TwoMacroTargetWitness base Z F) := by
  let p : Fin 2→Fin 2 := id
  let A := pairTriangleGuardSites L r p
  let V := fun i=>v (L.D i)
  obtain ⟨H⟩ := P.activate_guard_subset K0 sp mass r rz p (fun _ _ h=>h) c cp rep
  obtain ⟨σ,ss,⟨B⟩⟩ := P.covered_activated_lane sp r q rq p (fun _ _ h=>h) H
    (fun _=>0) (fun _=>AwgnFieldToolkit.le_refl) (fun z=>False.elim (by grind only))
    (fun a=>Or.inl ⟨a,rfl⟩)
  let ρ := fun t=>H.σ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences H.σ σ H.ss ss
  have ba i : ∀ j,L.A q i≠A j :=
    L.guard_sites_disjoint r p _ (L.aa q r (Ne.symm rq) i) (fun j=>Ne.symm (L.ad (p j) q i))
  have dfA i : ∀ j,F i≠A j := L.guard_sites_disjoint r p _ (fa i r) (fun j=>Ne.symm (df (p j) i))
  have y0 i : y i=(fun _=>0) := vanishes_if_spanning_polar_orthogonal V (P.b (Fin.natAdd 2 i)) (y i)
    (by simpa only [Fin.addCases_right] using P.be (Fin.natAdd 2 i)) (fun a=>fPerp a i)
  have b0 : (P.pk q).val=(fun _=>0) := vanishes_if_spanning_polar_orthogonal V (P.b (Fin.castAdd f q)) (P.pk q).val
    (by simpa only [Fin.addCases_left] using P.be (Fin.castAdd f q)) bPerp
  have zray : ∃ a:R,0≤a ∧ ∀ j,(0:R)= -(a*V 0 j) := ⟨0,AwgnFieldToolkit.le_refl,fun _=>by grind only⟩
  exact P.bounded_partner_target sp q qp ρ rs A (by omega) (L.guard_sites_mem r p) ba fg dfA (fun i=>fa i q)
    (fun t=>H.θ (σ t)) (fun t i=>le_of_lt (H.tp (σ t) i)) (fun t=>H.tm (σ t)) B.asPrepared
    (fun _=>0) (V 0) (AwgnFieldProjection.dot_self_nonneg _) zray (b0.symm ▸ zray)
    (fun i=>y0 i |>.symm ▸ zray) B.simpZero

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
