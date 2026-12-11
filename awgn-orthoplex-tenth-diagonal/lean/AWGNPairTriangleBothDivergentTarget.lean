import AWGNPairTriangleCoveredLane
import AWGNTwoHeterogeneousZeroTarget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 24000000 in
theorem PairTriangleTwoRegularDivergentPacket.both_divergent_target {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : PairTriangleTwoRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : PairTriangleTwoRegularDivergentPacket base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (mass : ∀ B∈base,ω B+coordSize (v B)=1)
    (both : ∀ r,(P.pk r).weight=0)
    (fg : ∀ i,F i∈base) (fa : ∀ i j k,F i≠L.A j k) (df : ∀ a i,L.D a≠F i) :
    Nonempty (TwoMacroTargetWitness base Z F) := by
  let c := fun i : Fin 2=>P.b (Fin.castAdd f i)
  let V := fun i=>v (L.D i)
  have n01 : (0:Fin 2)≠1 := by decide
  have n10 := Ne.symm n01
  obtain ⟨rep,pos,dis,yp⟩ := P.both_support_geometry both fg fa df
  obtain ⟨i,ip,iz,bz,bp⟩ := two_polar_disjoint_nonempty_supports_exact (c 0) (c 1) (P.b0 _)
    (pos 0) (pos 1) (dis 0 1 n01)
  let j := other_polar_label i
  have ij : i≠j := Ne.symm (other_polar_label_ne i)
  have oo : ∀ i : Fin 2,other_polar_label (other_polar_label i)=i := by decide
  have bz' : c 1 (other_polar_label j)=0 := by dsimp [j];rwa [oo]
  let p := fun _ : Fin 1=>i
  let q := fun _ : Fin 1=>j
  have pi : Function.Injective p := fun _ _ _=>Subsingleton.elim _ _
  have qi : Function.Injective q := fun _ _ _=>Subsingleton.elim _ _
  have singleton (i : Fin 2) (x : R) : coordinates (fun _ : Fin 1=>V i) (fun _=>x)=(fun k=>x*V i k) := by
    funext k
    simp only [AwgnFieldProjection.coordinates,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have pre0 : (P.pk 0).val=(fun k=> -(coordinates (fun a=>v (L.D (p a))) (fun _=>c 0 i) k)) := by
    calc
      _ = (fun k=> -(coordinates V (c 0) k)) := rep 0
      _ = (fun k=> -(c 0 i*V i k)) := by rw [two_polar_coordinates_singleton V (c 0) i iz]
      _ = _ := by change (fun k=> -(c 0 i*V i k))=(fun k=> -(coordinates (fun _ : Fin 1=>V i) (fun _=>c 0 i) k));rw [singleton]
  have pre1 : (P.pk 1).val=(fun k=> -(coordinates (fun a=>v (L.D (q a))) (fun _=>c 1 j) k)) := by
    calc
      _ = (fun k=> -(coordinates V (c 1) k)) := rep 1
      _ = (fun k=> -(c 1 j*V j k)) := by rw [two_polar_coordinates_singleton V (c 1) j bz']
      _ = _ := by change (fun k=> -(c 1 j*V j k))=(fun k=> -(coordinates (fun _ : Fin 1=>V j) (fun _=>c 1 j) k));rw [singleton]
  have cov0 a : (∃ t,p t=a) ∨ (P.pk 1).weight=0 ∧ 0<c 1 a := by
    rcases two_polar_label_covers i a with h|h
    · exact Or.inl ⟨0,h.symm⟩
    · rw [h];exact Or.inr ⟨both 1,bp⟩
  have cov1 a : (∃ t,q t=a) ∨ (P.pk 0).weight=0 ∧ 0<c 0 a := by
    rcases two_polar_label_covers i a with h|h
    · rw [h];exact Or.inr ⟨both 0,ip⟩
    · exact Or.inl ⟨0,h.symm⟩
  obtain ⟨H0⟩ := P.activate_guard_subset K0 sp mass 0 (both 0) p pi (fun _=>c 0 i) (fun _=>ip) pre0
  obtain ⟨σ,ss,⟨B0⟩⟩ := P.covered_activated_lane sp 0 1 n01 p pi H0 (c 1) (P.b0 _) (fun _=>rep 1) cov0
  let ρ := fun t=>H0.σ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences H0.σ σ H0.ss ss
  let Pρ := P.along ρ rs
  obtain ⟨H1⟩ := Pρ.activate_guard_subset K0 (fun t=>sp (ρ t)) mass 1 (both 1) q qi
    (fun _=>c 1 j) (fun _=>bp) pre1
  obtain ⟨τ,ts,⟨B1⟩⟩ := Pρ.covered_activated_lane (fun t=>sp (ρ t)) 1 0 n10 q qi H1
    (c 0) (P.b0 _) (fun _=>rep 0) cov1
  let μ := fun t=>H1.σ (τ t)
  have ms : StrictSteps μ := strict_steps_compose_sequences H1.σ τ H1.ss ts
  let ξ := fun t=>ρ (μ t)
  have xs : StrictSteps ξ := strict_steps_compose_sequences ρ μ rs ms
  let A := pairTriangleGuardSites L 0 p
  let B := pairTriangleGuardSites L 1 q
  have ba : ∀ k u,B k≠A u := by
    refine Fin.addCases (motive:=fun k=>∀ u,B k≠A u) ?_ ?_
    · intro k
      simp only [B,pairTriangleGuardSites,Fin.addCases_left]
      exact L.guard_sites_disjoint 0 p _ (L.aa 1 0 n10 k) (fun a=>Ne.symm (L.ad (p a) 1 k))
    · intro k
      simp only [B,pairTriangleGuardSites,Fin.addCases_right]
      exact L.guard_sites_disjoint 0 p _ (L.ad (q k) 0) (fun a h=>ij (L.di h).symm)
  have fA k : ∀ u,F k≠A u := L.guard_sites_disjoint 0 p _ (fa k 0) (fun a=>Ne.symm (df (p a) k))
  have fB k : ∀ u,F k≠B u := L.guard_sites_disjoint 1 q _ (fa k 1) (fun a=>Ne.symm (df (q a) k))
  have y0 k : y k=(fun _=>0) := by
    apply vanishes_if_spanning_polar_orthogonal V (P.b (Fin.natAdd 2 k)) (y k)
      (by simpa only [V,Fin.addCases_right] using P.be (Fin.natAdd 2 k))
    intro a
    rcases two_polar_label_covers i a with h|h
    · rw [h];exact yp 0 i k ip
    · rw [h];exact yp 1 j k bp
  have yz k d : RealConverges (fun t=>Z (ξ t) (F k) d) 0 := by
    have e := limit_along_strict_steps _ _ (P.yf k d) ξ xs
    rwa [congrFun (y0 k) d] at e
  have tgt := two_heterogeneous_zero_merges_target_edges (fun t=>P.W (ξ t)) (fun t=>Z (ξ t)) P.o
    (fun D=>D∈base) (fun t=>s (ξ t)) K P.Sa (fun t=>sp (ξ t)) A B (L.guard_sites_mem 0 p) (L.guard_sites_mem 1 q)
    ba (fun t=>H0.θ (σ (μ t))) (fun t=>H1.θ (τ t)) (fun t k=>le_of_lt (H0.tp (σ (μ t)) k))
    (fun t k=>le_of_lt (H1.tp (τ t) k)) (fun t=>H0.tm (σ (μ t))) (fun t=>H1.tm (τ t))
    (B0.along μ ms) B1 F fg fA fB yz
  exact ⟨⟨ξ,xs,3,4,A,B,by decide,by decide,L.guard_sites_mem 0 p,L.guard_sites_mem 1 q,ba,fA,fB,
    (fun t=>H0.θ (σ (μ t))),(fun t=>H1.θ (τ t)),(fun t k=>le_of_lt (H0.tp (σ (μ t)) k)),
    (fun t k=>le_of_lt (H1.tp (τ t) k)),(fun t=>H0.tm (σ (μ t))),(fun t=>H1.tm (τ t)),tgt⟩⟩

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
