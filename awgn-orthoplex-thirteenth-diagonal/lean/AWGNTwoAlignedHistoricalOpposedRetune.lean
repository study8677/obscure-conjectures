import AWGNPhysicalDoubleHistoryFromActualRates
import AWGNThreeSimplexesSecondSingletonOnHeadClosed
import AWGNNestedMacroCrossDeficitDominates
import AWGNTwoHistoryCompactAlignment

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 14000000 in
theorem aligned_historical_heads_opposed_retune {m n d a b h k : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {B : Fin b→CentroidBlock m}
    {E : Fin h→Fin d→R} {F : Fin k→Fin d→R}
    (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
    (R0 : ActivatedSimplexGuards W Z o good s K H Q S G fr B F) (time : ∀ t,R0.σ t=L.σ t)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (PA : HistoricalCompactOn L W0 ω v σ)
    (PB : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (ai : Function.Injective A) (bi : Function.Injective B)
    (sep : ∀ i j,A i≠B j) (i₀ : Fin a) (r : R) (rp : 0<r)
    (az : PA.weight=0) (bz : PB.weight=0)
    (opp : PA.val=(fun j=> -(r*PB.val j)))
    (an : ∃ j,PA.val j≠0) (bn : ∃ j,PB.val j≠0)
    (ei : CoordinateIndependent (Fin.cases PB.val (joinVectors E F))) :
    let L' := R0.withExactScheduleSix L.σ time
    let τ := fun t=>L.σ (σ t)
    let U := fun t=>coordinates (fun j=>Z (τ t) (A j)) (L.θ (σ t))
    let V := fun t=>coordinates (fun j=>Z (τ t) (B j)) (L'.θ (σ t))
    let RA := fun t=>orthogonalResidual (fun j=>W (τ t) (PA.block.p j)) (PA.block.hp t) (U t)
    let RB := fun t=>orthogonalResidual (fun j=>W (τ t) (PB.block.p j)) (PB.block.hp t) (V t)
    RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (RA t) (RB t)) K →
    let M : Fin (a+b)→CentroidBlock m := Fin.addCases A B
    ∃ J : Nat,∃ θ : Nat→Fin (a+b)→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (τ (t+J))*s (τ (t+J))*zeroSelfDeficit
         (fun l=>Z (τ (t+J)) (M l)) K i j*θ t j/θ t i) 0) ∧
      (∀ t i,dot (Fin.cases PB.val (joinVectors E F) i)
        (orthogonalResidual (W (τ (t+J))) (fr.2.2.2.2.2.2.2.1 (τ (t+J)))
          (coordinates (fun l=>Z (τ (t+J)) (M l)) (θ t)))=0) := by
  intro L' τ U V RA RB rel M
  let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>RA t) 0
  let u := fun t=>compactSiteWeight (fun _ : Fin 1=>RB t) 0
  let g := fun t=>L.g (σ t)
  let w := fun t=>L'.g (σ t)
  let hw := fr.2.2.2.2.2.2.2.1
  have ts := strict_steps_compose_sequences L.σ σ L.ss ss
  let frτ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
  let tail := fun (Y : Nat→R) (c : R) (h : RealConverges Y c)=>limit_along_strict_steps Y c h σ ss
  obtain ⟨i,ni⟩ := an
  obtain ⟨j,nj⟩ := bn
  have gap := vanishing_to_nonzero_scale_ratio
    (fun t=>orthogonalResidual (W (τ t)) (hw (τ t)) (U t) i) g κ (PA.val i) ni
    (fun _=>compact_weight_positive _ _) (tail _ _ (L.small i)) (PA.global i)
  have gap' := vanishing_to_nonzero_scale_ratio
    (fun t=>orthogonalResidual (W (τ t)) (hw (τ t)) (V t) j) w u (PB.val j) nj
    (fun _=>compact_weight_positive _ _) (tail _ _ (L'.small j)) (PB.global j)
  have room (T : Nat→Nat) (r : Nat→R) (l : Nat→R)
      (old : ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (r t/l t)≤C) (ts : StrictSteps T) :
      ∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (r (T t)/l (T t))≤C := by
    obtain ⟨C,C0,N,f⟩ := old
    exact ⟨C,C0,N,fun t ht=>f _ (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id T ts t))⟩
  have ga i j := room σ _ _ (L.cRoom i j) ss
  have gb i j := room σ _ _ (L'.cRoom i j) ss
  have neg := nested_fine_macro_deficit_limit U V RA RB κ u K PA.val PB.val
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
    (az ▸ PA.limW) (bz ▸ PB.limW) PA.limV PB.limV rel
  have goodM i : good (M i) := Fin.addCases (motive:=fun i=>good (M i))
    (fun i=>by simpa only [M,Fin.addCases_left] using ag i) (fun i=>by simpa only [M,Fin.addCases_right] using bg i) i
  have BG j : RealConverges (fun t=>u t*coordinates
      (fun i=>orthogonalResidual (W (τ t)) (hw (τ t)) (Z (τ t) (B i))) (L'.θ (σ t)) j) (PB.val j) := by
    have z := PB.global j
    change RealConverges (fun t=>u t*orthogonalResidual (W (τ t)) (hw (τ t)) (V t) j) (PB.val j) at z
    have eq : (fun t=>u t*orthogonalResidual (W (τ t)) (hw (τ t)) (V t) j)=(fun t=>u t*coordinates
      (fun i=>orthogonalResidual (W (τ t)) (hw (τ t)) (Z (τ t) (B i))) (L'.θ (σ t)) j) := by
      funext t
      simp only [V,weighted_projection_residual_commute]
    rw [eq] at z
    exact z
  exact multistage_double_history_retune_from_actual_rates (fun t=>W (τ t)) E F PB.val ei
    (fun t=>Z (τ t)) o good A B i₀ goodM (fin_join_injective_disjoint A B ai bi sep)
    (fun t=>s (τ t)) κ g u w K H Q S G frτ (fun t=>L.gp (σ t)) (fun _=>compact_weight_positive _ _)
    (fun _=>compact_weight_positive _ _) (fun t=>L'.gp (σ t)) gap gap'
    (fun t=>L.θ (σ t)) (fun t=>L.Cal (σ t)) (fun t=>L'.θ (σ t)) (fun t=>L'.Cal (σ t))
    (fun t=>L.tp (σ t)) (fun t=>L.tm (σ t)) (fun t=>L'.tp (σ t)) (fun t=>L'.tm (σ t))
    ga gb r (-(dot PA.val PB.val)) rp (fun i j=>tail _ _ (L.cL i j)) BG
    (fun i j=>tail _ _ (L'.cL i j)) (fun j=>by rw [←congrFun opp j];exact PA.global j)
    neg (fun i=>tail _ _ (L.sr i)) (fun i=>tail _ _ (L'.sr i))
    (fun i j=>tail _ _ (L.rate i j)) (fun i j=>tail _ _ (L'.rate i j))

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
