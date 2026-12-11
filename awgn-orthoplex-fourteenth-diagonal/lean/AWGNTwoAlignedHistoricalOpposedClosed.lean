import AWGNTwoAlignedHistoricalOpposedRetune
import AWGNStableGroupWitnessFromHead
import AWGNSimplexFamilyMergedTargetEdgesFiveSixResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 4500000 in
theorem aligned_historical_heads_opposed_closed_six {m n a b h k c f : Nat}
    {W : Nat→Fin n→Fin (n+6)→R} {W0 : Fin n→Fin (n+6)→R}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin (a+1)→CentroidBlock m} {B : Fin (b+1)→CentroidBlock m}
    {E : Fin h→Fin (n+6)→R} {F : Fin k→Fin (n+6)→R}
    (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
    (R0 : ActivatedSimplexGuards W Z o good s K H Q S G fr B F) (time : ∀ t,R0.σ t=L.σ t)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (PA : HistoricalCompactOn L W0 ω v σ)
    (PB : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (ai : Function.Injective A) (bi : Function.Injective B)
    (sep : ∀ i j,A i≠B j) (i₀ : Fin (a+1)) (r : R) (rp : 0<r)
    (az : PA.weight=0) (bz : PB.weight=0)
    (opp : PA.val=(fun j=> -(r*PB.val j)))
    (an : ∃ j,PA.val j≠0) (bn : ∃ j,PB.val j≠0)
    (ei : CoordinateIndependent (Fin.cases PB.val (joinVectors E F)))
    (C : Fin (c+1)→CentroidBlock m) (cg : ∀ i,good (C i))
    (ca : ∀ i j,C i≠A j) (cb : ∀ i j,C i≠B j)
    (cz : ∀ i,ω (C i)=0) (l : Fin (c+1)→R) (lp : ∀ i,0<l i)
    (lz : coordinates (fun j=>v (C j)) l=(fun _=>0))
    (pc : SimplexCompactCovering W W0 Z o good C s K S v id)
    (D : Fin f→CentroidBlock m) (dg : ∀ i,good (D i))
    (da : ∀ i j,D i≠A j) (db : ∀ i j,D i≠B j) (dc : ∀ i j,D i≠C j)
    (span : ∀ x : Fin (n+6)→R,(∀ i,dot (W0 i) x=0)→
      (∀ i,dot (Fin.cases PB.val (joinVectors E F) i) x=0)→
      (∀ j,dot (v (C j)) x=0)→x=(fun _=>0))
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (sp : ∀ t,0<s t)
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    let L' := R0.withExactScheduleSix L.σ time
    let τ := fun t=>L.σ (σ t)
    let U := fun t=>coordinates (fun j=>Z (τ t) (A j)) (L.θ (σ t))
    let V := fun t=>coordinates (fun j=>Z (τ t) (B j)) (L'.θ (σ t))
    let RA := fun t=>orthogonalResidual (fun j=>W (τ t) (PA.block.p j)) (PA.block.hp t) (U t)
    let RB := fun t=>orthogonalResidual (fun j=>W (τ t) (PB.block.p j)) (PB.block.hp t) (V t)
    RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (RA t) (RB t)) K →
    (∀ j,RealConverges (fun t=>orthogonalResidual (fun k=>W (τ t) (pc.p k)) (pc.h (τ t))
      (coordinates (fun k=>Z (τ t) (C k)) (pc.α (τ t))) j) 0) →
    (∀ i j,RealConverges (fun t=>Z (τ t) (D i) j) 0) →
    Nonempty (StableGroupTargetWitness 2 good Z D) := by
  intro L' τ U V RA RB rel c0 d0
  obtain ⟨J,θ,θp,θm,θr,θE⟩ :=
    aligned_historical_heads_opposed_retune L R0 time σ ss PA PB ag bg ai bi sep i₀ r rp az bz opp an bn ei rel
  have ts := strict_steps_compose_sequences L.σ σ L.ss ss
  let χ := fun t=>t+J
  have cs : StrictSteps χ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let ψ := fun t=>τ (χ t)
  have ps := strict_steps_compose_sequences τ χ ts cs
  let Lψ := fun (Y : Nat→R) (x : R) (h : RealConverges Y x)=>limit_along_strict_steps Y x h ψ ps
  let Lχ := fun (Y : Nat→R) (x : R) (h : RealConverges Y x)=>limit_along_strict_steps Y x h χ cs
  let frψ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G ψ ps fr
  let M : Fin ((a+1)+(b+1))→CentroidBlock m := Fin.addCases A B
  have mg i : good (M i) := Fin.addCases (motive:=fun i=>good (M i))
    (fun i=>by simpa only [M,Fin.addCases_left] using ag i) (fun i=>by simpa only [M,Fin.addCases_right] using bg i) i
  have dis X (xa : ∀ i,X≠A i) (xb : ∀ j,X≠B j) l : X≠M l := Fin.addCases (motive:=fun l=>X≠M l)
    (fun l=>by simpa only [M,Fin.addCases_left] using xa l) (fun l=>by simpa only [M,Fin.addCases_right] using xb l) l
  obtain ⟨δ,ds,score⟩ := simplex_family_with_zero_merge_target_edges_fiveSixResidual (fun _ : Fin 1=>c)
    (fun t=>W (ψ t)) W0 (fun i j=>Lψ _ _ (WL i j)) (fun t=>Z (ψ t)) o good (fun t=>s (ψ t)) K H Q S G (fun t=>sp (ψ t)) frψ
    M mg (fun _ _ e=>fin_join_injective_disjoint A B ai bi sep e) θ θp θm θr
    (Fin.cases PB.val (joinVectors E F)) (fun _=>C) (fun _=>cg) (fun _ i=>dis _ (ca i) (cb i))
    (fun i j ne=>(ne (Subsingleton.elim i j)).elim) v ω (fun _=>cz) (fun _=>l) (fun _=>lp) (fun _=>lz)
    (fun x xw xe xc=>span x xw xe (xc 0)) (fun _=>pc.rebase ψ ps) (fun _ j=>Lχ _ _ (c0 j))
    D dg (fun i=>dis _ (da i) (db i)) (fun i _=>dc i) (fun i j=>Lχ _ _ (d0 i j)) θE
    (fun D g=>Lψ _ _ (iw D g)) (fun D g j=>Lψ _ _ (iv D g j))
  let σ' := fun t=>ψ (δ t)
  have ss' := strict_steps_compose_sequences ψ δ ps ds
  exact stable_group_witness_from_head (fun _ : Fin 1=>c) good Z D M (fun _=>C) mg (fun _=>cg)
    (fun a _ j=>Ne.symm (dis _ (ca j) (cb j) a)) (fun a b ne=>(ne (Subsingleton.elim a b)).elim)
    (fun a j=>Ne.symm (dis _ (da j) (db j) a)) (fun _ j a=>Ne.symm (dc a j))
    σ' ss' (fun t=>θ (δ t)) (fun t _=>pc.α (σ' t)) (fun t j=>le_of_lt (θp (δ t) j)) (fun t=>θm (δ t))
    (fun t _ j=>le_of_lt (pc.ap (σ' t) j)) (fun t _=>pc.am (σ' t)) score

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
