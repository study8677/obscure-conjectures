import AWGNRetunedHeadPreparedSpareStable
import AWGNPreparedAndCenteredOpposedRetuneSix

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 15000000 in
theorem historical_and_centered_opposed_with_prepared_spare_closed_six {m n a b c h q f : Nat}
    {W : Nat→Fin n→Fin (n+6)→R} {W0 : Fin n→Fin (n+6)→R}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin (n+6)→R} (act : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (σ : Nat→Nat) (ss : StrictSteps σ) (PA : HistoricalCompactOn act W0 ω v σ)
    (ag : ∀ i,good (A i)) (ai : Function.Injective A) (i₀ : Fin a)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (B : Fin (b+1)→CentroidBlock m) (bg : ∀ i,good (B i)) (bi : Function.Injective B) (ab : ∀ i j,A i≠B j)
    (pb : SimplexCompactCovering W W0 Z o good B s K S v id) (bz : pb.weight=0)
    (RB : CenteredSimplexPhysicalRates W W0 Z o good B s K H Q S G fr v pb)
    (az : PA.weight=0) (r : R) (rp : 0<r)
    (opp : PA.val=(fun j=> -(r*pb.val j)))
    (EI : CoordinateIndependent (Fin.cases pb.val (joinVectors E (fun j : Fin b=>v (B j.succ)))))
    (D : CentroidBlock m) (dg : good D) (dz : ω D=0) (da : ∀ j,D≠A j) (db : ∀ j,D≠B j)
    (sponsor : HistoricalGuardSponsor W Z o good s K S (v D))
    (sA : ∀ i j,sponsor.atoms i≠A j) (sB : ∀ i j,sponsor.atoms i≠B j)
    (O : Fin q→CentroidBlock m) (og : ∀ i,good (O i)) (oz : ∀ i,ω (O i)=0)
    (oa : ∀ i j,O i≠A j) (ob : ∀ i j,O i≠B j)
    (l : Fin q→R) (lp : ∀ i,0<l i) (lz : coordinates (fun j=>v (O j)) l=(fun _=>0))
    (span : ∀ x : Fin (n+6)→R,(∀ i,dot (W0 i) x=0)→
      (∀ i,dot (Fin.cases pb.val (joinVectors E (fun j : Fin b=>v (B j.succ))) i) x=0)→
      dot (v D) x=0→(∀ j,dot (v (O j)) x=0)→x=(fun _=>0))
    (C : Fin (c+1)→CentroidBlock m) (cg : ∀ i,good (C i))
    (ca : ∀ i j,C i≠A j) (cb : ∀ i j,C i≠B j)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fc : ∀ i j,F i≠C j) :
    let τ := fun t=>act.σ (σ t)
    let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (act.θ (σ t))
    let V := fun t=>coordinates (fun i=>Z (τ t) (B i)) (pb.α (τ t))
    let Ra := fun t=>orthogonalResidual (fun j=>W (τ t) (PA.block.p j)) (PA.block.hp t) (U t)
    let Rb := fun t=>orthogonalResidual (fun j=>W (τ t) (pb.p j)) (pb.h (τ t)) (V t)
    RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (Ra t) (Rb t)) K →
    ∀ (γ : Nat→Fin (c+1)→R) (_gp : ∀ t i,0≤γ t i) (_gm : ∀ t,finSum (γ t)=1)
      (PC : PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S C γ),
      (∀ j,RealConverges (fun t=>orthogonalResidual (fun i=>W (τ t) (PC.p i)) (PC.hp t)
        (coordinates (fun i=>Z (τ t) (C i)) (γ t)) j) 0) →
      (∀ i j,RealConverges (fun t=>Z (τ t) (F i) j) 0) →
      Nonempty (StableGroupTargetWitness 2 good Z F) := by
  intro τ U V Ra Rb rel γ gp gm PC c0 f0
  have ts := strict_steps_compose_sequences act.σ σ act.ss ss
  let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Ra t) 0
  have nz : ∃ j,PA.val j≠0 := by
    apply Classical.byContradiction
    intro no
    have z : PA.val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>no ⟨j,h⟩))
    have m := PA.mass
    rw [az,z] at m
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m
    grind only
  obtain ⟨χ,cs,θ,θp,θm,θr,θE⟩ := prepared_and_centered_opposed_retune_six W W0 Z o good s K H Q S G K0 sp fr
    A ag ai i₀ E act B bg bi ab v pb bz RB σ ss κ (fun _=>compact_weight_positive _ _) Ra
    (az ▸ PA.limW) PA.val r rp opp nz EI PA.limV PA.global rel
  let ψ := fun t=>τ (χ t)
  have ps := strict_steps_compose_sequences τ χ ts cs
  let Lψ := fun (X : Nat→R) (r : R) (h : RealConverges X r)=>limit_along_strict_steps X r h ψ ps
  let Lχ := fun (X : Nat→R) (r : R) (h : RealConverges X r)=>limit_along_strict_steps X r h χ cs
  let frψ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G ψ ps fr
  let M : Fin (a+(b+1))→CentroidBlock m := Fin.addCases A B
  have mg i : good (M i) := Fin.addCases (motive:=fun i=>good (M i))
    (fun i=>by simpa only [M,Fin.addCases_left] using ag i) (fun i=>by simpa only [M,Fin.addCases_right] using bg i) i
  have ms X (a : ∀ j,X≠A j) (b : ∀ j,X≠B j) i : X≠M i := Fin.addCases (motive:=fun i=>X≠M i)
    (fun i=>by simpa only [M,Fin.addCases_left] using a i) (fun i=>by simpa only [M,Fin.addCases_right] using b i) i
  obtain ⟨δ⟩ := retuned_head_and_prepared_spare_stable_six (fun t=>W (ψ t)) W0 (fun i j=>Lψ _ _ (WL i j))
    (fun t=>Z (ψ t)) o good (fun t=>s (ψ t)) K H Q S G (fun t=>sp (ψ t)) frψ
    M mg (fin_join_injective_disjoint A B ai bi ab) θ θp θm θr
    (Fin.cases pb.val (joinVectors E (fun j : Fin b=>v (B j.succ)))) ω v θE
    (fun D h=>Lψ _ _ (iw D h)) (fun D h j=>Lψ _ _ (iv D h j))
    D dg dz (ms D da db) (sponsor.along ψ ps) (fun i=>ms _ (sA i) (sB i))
    O og oz (fun i=>ms _ (oa i) (ob i)) l lp lz span C cg (fun i=>ms _ (ca i) (cb i))
    (fun t=>γ (χ t)) (fun t=>gp (χ t)) (fun t=>gm (χ t))
    (PC.alongPreparedFamily χ cs) (fun i=>Lχ _ _ (c0 i))
    F fg fi (fun i=>ms _ (fa i) (fb i)) fc (fun i j=>Lχ _ _ (f0 i j))
  exact ⟨⟨(fun t=>ψ (δ.σ t)),strict_steps_compose_sequences ψ δ.σ ps δ.ss,
    δ.arity,δ.A,δ.ag,δ.aa,δ.af,δ.α,δ.ap,δ.am,δ.edges⟩⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
