import AWGNPairTriangleActivateGuards
import AWGNCompactPreparedOptionalGuardFive
import AWGNTenthOneFreeTargetWitness

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 15500000 in
theorem PairTriangleTwoRegularDivergentPacket.compact_after_activation {m n f b : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : PairTriangleTwoRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : PairTriangleTwoRegularDivergentPacket base ω v L F y Z s K)
    (sp : ∀ t,0<s t) (r q : Fin 2) (rq : r≠q)
    (p : Fin b→Fin 2) (pi : Function.Injective p)
    (H : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
      (pairTriangleGuardSites L r p) (pairTriangleGuardProbes L r p)) :
    let M := pairTriangleGuardSites L r p
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ Ω : R,∃ x : Fin (n+5)→R,
    ∃ B : PreparedBlockCrossBudget (fun t=>P.W (H.σ (σ t))) (fun t=>Z (H.σ (σ t))) P.o
      (fun D=>D∈base) (fun t=>s (H.σ (σ t))) K P.Sa M (fun t=>H.θ (σ t)),
    let U := fun t=>coordinates (fun i=>Z (H.σ (σ t)) (M i)) (H.θ (σ t))
    let Q := fun t=>orthogonalResidual (fun i=>P.W (H.σ (σ t)) (B.p i)) (B.hp t) (U t)
    let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
    let norm := fun t=>orthogonalResidual (P.W (H.σ (σ t))) (P.frame.2.2.2.2.2.2.2.1 (H.σ (σ t))) (U t)
    RealConverges κ Ω ∧ (∀ j,RealConverges (fun t=>κ t*Q t j) (x j)) ∧
    (∀ j,RealConverges (fun t=>κ t*norm t j) (x j)) ∧ Ω+coordSize x=1 ∧
    (∀ i,dot (P.W0 i) x=0) ∧ (∀ i j,dot (v (L.A i j)) x=0) ∧
    (∀ i,dot (v (L.D (p i))) x=0) ∧ (∀ i,dot (v (L.D i)) x≤0) ∧
    ((P.pk q).weight=0→dot x (P.pk q).val≤0) := by
  intro M
  let Pρ := P.along H.σ H.ss
  let good := fun D=>D∈base
  have bm i : ∀ j,L.A q i≠M j := L.guard_sites_disjoint r p _ (L.aa q r (Ne.symm rq) i)
    (fun j=>Ne.symm (L.ad (p j) q i))
  obtain ⟨k,p',loc,po,inje,co,_,hp⟩ :=
    selected_union_owner_frame Pρ.W Pρ.frame.2.2.2.2.2.2.2.1 P.o M (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  obtain ⟨σ,ss,Ω,x,wL,xL,xG,xM,xW,xE,pol,guard,B,eq⟩ :=
    compact_merge_against_optional_guard_five Pρ.W Pρ.W0 Pρ.WL (fun t=>Z (H.σ t)) P.o good
      (fun t=>s (H.σ t)) K P.H P.Q P.Sa P.Ga (fun t=>sp (H.σ t)) Pρ.frame
      M (L.guard_sites_mem r p) (fun _ _ h=>L.guard_sites_injective r p pi h) p' loc inje po co hp
      H.θ H.tp H.tm H.rate (pairTriangleGuardProbes L r p) (L.A q) (L.am q) bm v ω (Pρ.pk q)
      H.probe Pρ.iw Pρ.iv
  have ownE i : dot (v (L.A r (pairTriangleLocalTail r i))) x=0 := by
    simpa only [pairTriangleGuardProbes,joinVectors,Fin.addCases_left] using xE (Fin.castAdd b i)
  have otherA : ∀ i,dot (v (L.A q i)) x=0 :=
    positive_dependency_polar_is_orthogonal (fun i=>v (L.A q i)) (L.l q) (L.lp q) (L.lz q) x
      (fun i=>pol _ (L.am q i) (bm i) (L.az q i))
  have anyA i : ∀ j,dot (v (L.A i j)) x=0 := by
    rcases two_polar_label_covers r i with h|h
    · subst i;exact L.tails_orthogonal_implies_own_orthogonal r x ownE
    · have qr : q=other_polar_label r := by
        rcases two_polar_label_covers r q with hq|hq
        · exact False.elim (rq hq.symm)
        · exact hq
      rw [h,←qr]
      exact otherA
  have ownD i : dot (v (L.D (p i))) x=0 := by
    simpa only [pairTriangleGuardProbes,joinVectors,Fin.addCases_right] using xE (Fin.natAdd (pairTriangleBlockRank r) i)
  have allD i : dot (v (L.D i)) x≤0 := by
    by_cases J : ∃ j,p j=i
    · obtain ⟨j,h⟩ := J
      rw [←h,ownD]
      exact AwgnFieldToolkit.le_refl
    · exact pol _ (L.dm i) (L.guard_sites_disjoint r p _ (L.ad i r) (fun k h=>J ⟨k,(L.di h).symm⟩)) (L.dz i)
  let U := fun t=>coordinates (fun i=>Z (H.σ (σ t)) (M i)) (H.θ (σ t))
  let Q := fun t=>orthogonalResidual (fun i=>P.W (H.σ (σ t)) (B.p i)) (B.hp t) (U t)
  let Q' := fun t=>orthogonalResidual (fun i=>Pρ.W (σ t) (p' i)) (hp (σ t)) (U t)
  have EF : Q=Q' := funext eq
  have qL : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0) Ω := by rw [EF];exact wL
  have yL j : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0*Q t j) (x j) := by rw [EF];exact xL j
  have yG j : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0*
        orthogonalResidual (P.W (H.σ (σ t))) (P.frame.2.2.2.2.2.2.2.1 (H.σ (σ t))) (U t) j) (x j) := by rw [EF];exact xG j
  exact ⟨σ,ss,Ω,x,B,qL,yL,yG,xM,xW,anyA,ownD,allD,guard⟩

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
