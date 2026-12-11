import AWGNTenthBothDivergentCoveredLane
import AWGNThreeGuardInitialPreparedMacro
import AWGNThreeGuardOneFreeRay

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def PreparedBlockCrossBudget.along {m n d a : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K S : R} {A : Fin a→CentroidBlock m} {γ : Nat→Fin a→R}
    (P : PreparedBlockCrossBudget W Z o good s K S A γ) (σ : Nat→Nat) (ss : StrictSteps σ) :
    PreparedBlockCrossBudget (fun t=>W (σ t)) (fun t=>Z (σ t)) o good (fun t=>s (σ t)) K S A (fun t=>γ (σ t)) := by
  let L := fun (u : Nat→R) (a : R) (H : RealConverges u a)=>limit_along_strict_steps u a H σ ss
  exact ⟨P.r,P.p,P.loc,P.po,(fun t=>P.hp (σ t)),
    (fun t=>P.loss (σ t)),(fun t=>P.axis (σ t)),(fun t=>P.coeff (σ t)),
    (fun t=>P.loss0 _),(fun t=>P.axis0 _),(fun t=>P.coeff0 _),
    L _ _ P.lossL,L _ _ P.axisL,L _ _ P.coeffL,
    (fun t=>P.ext (σ t)),(fun t=>P.ax (σ t)),(fun t=>P.budget (σ t))⟩

set_option maxHeartbeats 13000000 in
theorem TwoPairsThreeRegularDivergentPacket.compact_historical_lane {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : TwoPairsThreeRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TwoPairsThreeRegularDivergentPacket base ω v L F y Z s K)
    (sp : ∀ t,0<s t) (r q : Fin 2) (rq : r≠q) (zq : (P.pk q).weight=0)
    (H : ThreeGuardPreparedMacro P r) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ Ω : R, ∃ x : Fin (n+5)→R,
    ∃ B : PreparedBlockCrossBudget (fun t=>P.W (H.ρ (σ t))) (fun t=>Z (H.ρ (σ t))) P.o
        (fun D=>D∈base) (fun t=>s (H.ρ (σ t))) K P.Sa H.A (fun t=>H.α (σ t)),
    let U := fun t=>coordinates (fun i=>Z (H.ρ (σ t)) (H.A i)) (H.α (σ t))
    let Q := fun t=>orthogonalResidual (fun i=>P.W (H.ρ (σ t)) (B.p i)) (B.hp t) (U t)
    let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
    let norm := fun t=>orthogonalResidual (P.W (H.ρ (σ t))) (P.frame.2.2.2.2.2.2.2.1 (H.ρ (σ t))) (U t)
    RealConverges κ Ω ∧
    (∀ j,RealConverges (fun t=>κ t*Q t j) (x j)) ∧
    (∀ j,RealConverges (fun t=>κ t*norm t j) (x j)) ∧ Ω+coordSize x=1 ∧
    (∀ i,dot (P.W0 i) x=0) ∧ (∀ i,dot (v (L.A i 0)) x=0) ∧
    (∀ i,dot (v (L.D (H.pick i))) x=0) ∧
    (∀ D,D∈base→(∀ j,D≠H.A j)→ω D=0→dot (v D) x≤0) ∧ dot x (P.pk q).val≤0 := by
  let Pρ := P.along H.ρ H.ps
  let good := fun D=>D∈base
  have bA i : ∀ j,L.A q i≠H.A j := H.dis _ (L.aa q r (Ne.symm rq) i) (fun j=>Ne.symm (L.ad (H.pick j) q i))
  obtain ⟨k,p,loc,po,pi,co,_,hp⟩ :=
    selected_union_owner_frame Pρ.W Pρ.frame.2.2.2.2.2.2.2.1 P.o H.A (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  let pc := simplex_covering_from_opposite_pair_five (Pρ.pk q) (P.c q) (P.op q)
  obtain ⟨σ,ss,Ω,x,wL,xL,xG,xM,xW,xE,pol,guard,B,eq⟩ :=
    compact_merge_against_external_guard_five Pρ.W P.W0 Pρ.WL (fun t=>Z (H.ρ t)) P.o good
      (fun t=>s (H.ρ t)) K P.H P.Q P.Sa P.Ga (fun t=>sp (H.ρ t)) Pρ.frame
      H.A H.ag (fun _ _ h=>H.ai h) p loc pi po co hp H.α H.ap H.am H.rate H.E
      (L.A q) (L.am q) bA v ω pc zq H.probe Pρ.iw Pρ.iv
  have xA i : dot (v (L.A i 0)) x=0 := by
    rcases two_polar_label_covers r i with h|h
    · rw [h];exact (H.known x xE).1
    · have qr : q=other_polar_label r := by
        rcases two_polar_label_covers r q with hq|hq
        · exact False.elim (rq hq.symm)
        · exact hq
      rw [h,←qr]
      exact positive_dependency_polar_is_orthogonal (fun i=>v (L.A q i)) (L.l q) (L.lp q) (L.lz q) x
        (fun i=>pol _ (L.am q i) (bA i) (L.az q i)) 0
  let U := fun t=>coordinates (fun i=>Z (H.ρ (σ t)) (H.A i)) (H.α (σ t))
  let Q := fun t=>orthogonalResidual (fun i=>P.W (H.ρ (σ t)) (B.p i)) (B.hp t) (U t)
  let Q' := fun t=>orthogonalResidual (fun i=>Pρ.W (σ t) (p i)) (hp (σ t)) (U t)
  have EF : Q=Q' := funext eq
  have qL : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0) Ω := by rw [EF];exact wL
  have yL j : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0*Q t j) (x j) := by rw [EF];exact xL j
  have yG j : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0*
        orthogonalResidual (P.W (H.ρ (σ t))) (P.frame.2.2.2.2.2.2.2.1 (H.ρ (σ t))) (U t) j) (x j) := by rw [EF];exact xG j
  exact ⟨σ,ss,Ω,x,B,qL,yL,yG,xM,xW,xA,(H.known x xE).2,pol,guard⟩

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
