import AWGNTenthOneFreeBothLanes
import AWGNPairTriangleReactivateLastGuard

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem PairTriangleTwoRegularDivergentPacket.proper_support_single_target {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : PairTriangleTwoRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : PairTriangleTwoRegularDivergentPacket base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (mass : ∀ B∈base,ω B+coordSize (v B)=1)
    (r q i : Fin 2) (rq : r≠q) (rz : (P.pk r).weight=0) (qp : 0<(P.pk q).weight)
    (c : R) (cp : 0<c)
    (rep : ∀ j,(P.pk r).val j= -(c*v (L.D i) j))
    (sep : dot (v (L.D (other_polar_label i))) (v (L.D i))=0)
    (bPerp : dot (v (L.D i)) (P.pk q).val=0) (fPerp : ∀ a,dot (v (L.D i)) (y a)=0)
    (fg : ∀ i,F i∈base) (fa : ∀ i j k,F i≠L.A j k) (df : ∀ a i,L.D a≠F i) :
    Nonempty (TwoMacroTargetWitness base Z F) := by
  let p := fun _ : Fin 1=>i
  let j := other_polar_label i
  let A := pairTriangleGuardSites L r p
  let E := pairTriangleGuardProbes L r p
  let V := fun _ : Fin 1=>v (L.D j)
  let g := v (L.D j)
  have g0 : 0≤dot g g := AwgnFieldProjection.dot_self_nonneg _
  have ij : i≠j := Ne.symm (other_polar_label_ne i)
  obtain ⟨br,yr,ray⟩ := P.one_guard_free_ray mass i q sep bPerp fPerp
  have pi : Function.Injective p := fun _ _ _=>Subsingleton.elim _ _
  have pre : (P.pk r).val=(fun k=> -(coordinates (fun a=>v (L.D (p a))) (fun _=>c) k)) := by
    funext k
    simp only [AwgnFieldProjection.coordinates,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero,p]
    exact rep k
  obtain ⟨H⟩ := P.activate_guard_subset K0 sp mass r rz p pi (fun _=>c) (fun _=>cp) pre
  obtain ⟨σ,ss,Ω,x,B,wL,xL,xG,xM,xW,xA,xD,pol,_guard⟩ := P.compact_after_activation sp r q rq p pi H
  let ρ := fun t=>H.σ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences H.σ σ H.ss ss
  let U := fun t=>coordinates (fun k=>Z (ρ t) (A k)) (H.θ (σ t))
  let Q := fun t=>orthogonalResidual (fun k=>P.W (ρ t) (B.p k)) (B.hp t) (U t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
  obtain ⟨β,bn,bl⟩ := ray x xW xA (xD 0) (pol j)
  have ba k := L.guard_sites_disjoint r p (L.A q k) (L.aa q r (Ne.symm rq) k) (fun a=>Ne.symm (L.ad (p a) q k))
  have fA k := L.guard_sites_disjoint r p (F k) (fa k r) (fun a=>Ne.symm (df (p a) k))
  have fB k := fa k q
  by_cases op : 0<Ω
  · have qL k : RealConverges (fun t=>Q t k) (x k/Ω) := recovery_limit_when_weight_positive _ _ _ _ op wL (xL k)
    exact P.bounded_partner_target sp q qp ρ rs A (by omega) (L.guard_sites_mem r p) ba fg fA fB
      (fun t=>H.θ (σ t)) (fun t k=>le_of_lt (H.tp (σ t) k)) (fun t=>H.tm (σ t)) B (fun k=>x k/Ω) g g0
      (ray_divided_by_positive_scale g x Ω op ⟨β,bn,bl⟩) br yr qL
  · have on : 0≤Ω := limit_preserves_le (fun _=>0) w _ _ (limit_const 0) wL
      ⟨0,fun t _=>le_of_lt (compact_weight_positive _ _)⟩
    have oz : Ω=0 := by grind only
    have xM' : (0:R)+coordSize x=1 := by rwa [oz] at xM
    have βp := coefficient_positive_on_divergent_free_ray x g β bn bl xM'
    obtain ⟨HA⟩ := P.reactivate_last_guard K0 sp r i sep H σ ss β βp B (oz ▸ wL)
      (fun k=>by have M := xL k;rw [bl k] at M;exact M)
      (fun k=>by have M := xG k;rw [bl k] at M;exact M)
    let A' : Fin ((pairTriangleArity r+1)+1)→CentroidBlock m := Fin.addCases A (fun _ : Fin 1=>L.D j)
    let E' := joinVectors E V
    have da k : L.D j≠A k := L.guard_sites_disjoint r p _ (L.ad j r) (fun _ h=>ij (L.di h).symm) k
    have ai : Function.Injective A' := fin_join_injective_disjoint A (fun _ : Fin 1=>L.D j)
      (L.guard_sites_injective r p pi) (fun _ _ _=>Subsingleton.elim _ _) (fun k _=>Ne.symm (da k))
    have ag k : A' k∈base := Fin.addCases (motive:=fun k=>A' k∈base)
      (fun k=>by simpa only [A',Fin.addCases_left] using L.guard_sites_mem r p k)
      (fun _=>by simpa only [A',Fin.addCases_right] using L.dm j) k
    have neq D (old : ∀ k,D≠A k) (new : D≠L.D j) : ∀ k,D≠A' k := Fin.addCases (motive:=fun k=>D≠A' k)
      (fun k=>by simpa only [A',Fin.addCases_left] using old k)
      (fun _=>by simpa only [A',Fin.addCases_right] using new)
    have xKnown (z : Fin (n+5)→R) (zE : ∀ k,dot (E' k) z=0) :
        (∀ a,dot (v (L.A r a)) z=0) ∧ (∀ a,dot (v (L.D a)) z=0) := by
      have old k : dot (E k) z=0 := by simpa only [E',joinVectors,Fin.addCases_left] using zE (Fin.castAdd 1 k)
      have ownA k : dot (v (L.A r (pairTriangleLocalTail r k))) z=0 := by
        simpa only [E,pairTriangleGuardProbes,joinVectors,Fin.addCases_left] using old (Fin.castAdd 1 k)
      refine ⟨L.tails_orthogonal_implies_own_orthogonal r z ownA,?_⟩
      intro a
      rcases two_polar_label_covers i a with h|h
      · rw [h]
        simpa only [E,p,pairTriangleGuardProbes,joinVectors,Fin.addCases_right] using
          old (Fin.natAdd (pairTriangleBlockRank r) (0:Fin 1))
      · rw [h]
        simpa only [E',j,V,joinVectors,Fin.addCases_right] using
          zE (Fin.natAdd (pairTriangleBlockRank r+1) (0:Fin 1))
    obtain ⟨τ,ts,⟨AP⟩⟩ := P.terminal_probe_span sp r q rq A' ag ai
      (fun k=>neq _ (ba k) (Ne.symm (L.ad j q k))) E' xKnown HA.σ HA.ss HA.θ HA.tp HA.tm HA.rate HA.probe
    let ξ := fun t=>HA.σ (τ t)
    have xs : StrictSteps ξ := strict_steps_compose_sequences HA.σ τ HA.ss ts
    have zray : ∃ a:R,0≤a ∧ ∀ k,(0:R)= -(a*g k) := ⟨0,AwgnFieldToolkit.le_refl,fun _=>by grind only⟩
    exact P.bounded_partner_target sp q qp ξ xs A' (by omega) ag
      (fun k=>neq _ (ba k) (Ne.symm (L.ad j q k))) fg (fun k=>neq _ (fA k) (Ne.symm (df j k))) fB
      (fun t=>HA.θ (τ t)) (fun t k=>le_of_lt (HA.tp (τ t) k)) (fun t=>HA.tm (τ t)) AP.asPrepared
      (fun _=>0) g g0 zray br yr AP.simpZero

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
