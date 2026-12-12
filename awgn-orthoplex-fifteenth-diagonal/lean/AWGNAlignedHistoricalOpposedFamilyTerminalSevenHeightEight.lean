import AWGNPhysicalDoubleHistoryCalibratedRetune
import AWGNOneMacroHistorySolveSevenResidual
import AWGNNestedSharpFromActualRate
import AWGNPreparedSingleMergeNoGuardsSevenResidual
import AWGNPhysicalDoubleHistoryFromActualRates
import AWGNThreeSimplexesSecondSingletonOnHeadClosed
import AWGNNestedMacroCrossDeficitDominates
import AWGNTwoHistoryCompactAlignment

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 14000000 in
theorem aligned_historical_heads_opposed_with_guard_family_terminal_seven_height_eight {m n a b h k f e : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin a→CentroidBlock m} {B : Fin b→CentroidBlock m}
    {E : Fin h→Fin (n+7)→R} {F : Fin k→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B F) (time : ∀ t,R0.σ t=L.σ t)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (PA : HistoricalCompactOn L W0 ω v σ)
    (PB : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (i₀ : Fin a) (ag : ∀ i,A i∈base) (bg : ∀ i,B i∈base) (ai : Function.Injective A) (bi : Function.Injective B)
    (sep : ∀ i j,A i≠B j)
    (D : Fin e→CentroidBlock m) (dg : ∀ u,D u∈base) (dz : ∀ u,ω (D u)=0)
    (da : ∀ u i,D u≠A i) (db : ∀ u j,D u≠B j)
    (di : Function.Injective D)
    (de : ∀ u j,u≠j→dot (v (D u)) (v (D j))≤0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (r : R) (rp : 0<r)
    (az : PA.weight=0) (bz : PB.weight=0)
    (opp : PA.val=(fun j=> -(r*PB.val j)))
    (an : ∃ j,PA.val j≠0) (bn : ∃ j,PB.val j≠0)
    (ei : CoordinateIndependent (Fin.cases PB.val (joinVectors E F)))
    (ew : ∀ i j,dot (W0 i) (Fin.cases PB.val (joinVectors E F) j)=0)
    (ed : ∀ i j,dot (Fin.cases PB.val (joinVectors E F) i) (v (D j))=0)
    (dv : CoordinateIndependent (fun j=>v (D j)))
    (dim : ((h+k)+1)+0+e=7)
    (Y : Fin f→CentroidBlock m) (yg : ∀ i,Y i∈base)
    (ya : ∀ i j,Y i≠A j) (yb : ∀ i j,Y i≠B j) (yd : ∀ i j,Y i≠D j)
    (y : Fin f→Fin (n+7)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (Y i) j) (y i j))
    (ey : ∀ i j,dot (Fin.cases PB.val (joinVectors E F) i) (y j)=0) :
    let L' := R0.withExactScheduleSix L.σ time
    let τ := fun t=>L.σ (σ t)
    let U := fun t=>coordinates (fun j=>Z (τ t) (A j)) (L.θ (σ t))
    let V := fun t=>coordinates (fun j=>Z (τ t) (B j)) (L'.θ (σ t))
    let RA := fun t=>orthogonalResidual (fun j=>W (τ t) (PA.block.p j)) (PA.block.hp t) (U t)
    let RB := fun t=>orthogonalResidual (fun j=>W (τ t) (PB.block.p j)) (PB.block.hp t) (V t)
    RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (RA t) (RB t)) K →
    OneMacroTerminalSevenResidual base Z Y (f+1) := by
  intro L' τ U V RA RB rel
  let good := fun D=>D∈base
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
  have gapB := vanishing_to_nonzero_scale_ratio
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

  let M : Fin (a+b)→CentroidBlock m := Fin.addCases A B
  have mi : Function.Injective M := fin_join_injective_disjoint A B ai bi sep
  have mg (i : Fin (a+b)) : good (M i) := Fin.addCases (motive:=fun i=>good (M i))
    (fun j=>by simpa only [M,Fin.addCases_left] using ag j)
    (fun j=>by simpa only [M,Fin.addCases_right] using bg j) i
  have yf l (i : Fin (a+b)) : Y l≠M i := Fin.addCases (motive:=fun i=>Y l≠M i)
    (fun j=>by simpa only [M,Fin.addCases_left] using ya l j)
    (fun j=>by simpa only [M,Fin.addCases_right] using yb l j) i
  have df (u : Fin e) (i : Fin (a+b)) : D u≠M i := Fin.addCases (motive:=fun i=>D u≠M i)
    (fun j=>by simpa only [M,Fin.addCases_left] using da u j)
    (fun j=>by simpa only [M,Fin.addCases_right] using db u j) i
  let ri := fun t i=>orthogonalResidual (W (τ t)) (hw (τ t)) (Z (τ t) (M i))
  let ar := fun t i=>orthogonalResidual (W (τ t)) (hw (τ t)) (Z (τ t) (A i))
  let br := fun t i=>orthogonalResidual (W (τ t)) (hw (τ t)) (Z (τ t) (B i))
  have riE t : ri t=joinVectors (ar t) (br t) := by
    funext i
    refine Fin.addCases (motive:=fun i=>ri t i=joinVectors (ar t) (br t) i) ?_ ?_ i
    · intro i;simp only [ri,ar,M,joinVectors,Fin.addCases_left]
    · intro i;simp only [ri,br,M,joinVectors,Fin.addCases_right]
  have be t : coordinates (br t) (L'.θ (σ t))=orthogonalResidual (W (τ t)) (hw (τ t)) (V t) := by
    unfold V br
    rw [weighted_projection_residual_commute]
  obtain ⟨J,θ,θp,θm,rate,pb,gh,cal,ghp,van,sr,cr,cl⟩ :=
    multistage_double_history_calibrated_retune_from_actual_rates (fun t=>W (τ t)) E F PB.val ei
      (fun t=>Z (τ t)) o good A B i₀ mg mi (fun t=>s (τ t)) κ g u w K H Q S G frτ
      (fun t=>L.gp (σ t)) (fun _=>compact_weight_positive _ _) (fun _=>compact_weight_positive _ _)
      (fun t=>L'.gp (σ t)) gap gapB (fun t=>L.θ (σ t)) (fun t=>L.Cal (σ t)) (fun t=>L'.θ (σ t)) (fun t=>L'.Cal (σ t))
      (fun t=>L.tp (σ t)) (fun t=>L.tm (σ t)) (fun t=>L'.tp (σ t)) (fun t=>L'.tm (σ t))
      ga gb r (-(dot PA.val PB.val)) rp (fun i j=>tail _ _ (L.cL i j))
      (fun j=>by
        change RealConverges (fun t=>u t*coordinates (br t) (L'.θ (σ t)) j) (PB.val j)
        simpa only [be] using (show RealConverges (fun t=>u t*orthogonalResidual (W (τ t)) (hw (τ t)) (V t) j) (PB.val j) from PB.global j))
      (fun i j=>tail _ _ (L'.cL i j))
      (fun j=>by rw [←congrFun opp j];exact PA.global j)
      neg (fun i=>tail _ _ (L.sr i)) (fun i=>tail _ _ (L'.sr i))
      (fun i j=>tail _ _ (L.rate i j)) (fun i j=>tail _ _ (L'.rate i j))
  let η := fun t=>τ (t+J)
  have es : StrictSteps η := strict_steps_compose_sequences τ _ ts (fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J)
  have cl' i j : RealConverges (fun t=>coordinates (ri (t+J)) (cal t i) j) (Fin.cases PB.val (joinVectors E F) i j) := by
    simpa only [riE] using cl i j
  let E0 : Fin ((h+k)+1)→Fin (n+7)→R := Fin.cases PB.val (joinVectors E F)
  have hist i j (ne : i≠j) : NestedDirectedSharpGauges (fun t=>s (η t)) (fun t=>θ t i) (fun t=>θ t j)
      (fun t=>K-dot (Z (η t) (M i)) (Z (η t) (M j))) := by
    apply directed_sharp_gauges_of_exact_rate _ _ _ _ (fun t=>sp (η t)) (fun t=>θp t i) (fun t=>θp t j)
    simpa only [zeroSelfDeficit,ne,ite_false,η,M] using rate i j
  let S0 : ActivatedSimplexGuards W Z o good s K H Q S G fr M E0 :=
    ⟨η,es,θ,θp,θm,rate,pb,gh,ghp,van,sr,(fun i j ne=>Or.inr (hist i j ne)),cal,cl',cr⟩
  let state : OneMacroHistoryStateSevenResidual base W W0 Z o s K H Q S G fr ω v Y y 0 e :=
    ⟨_,_,dim,M,E0,D,(by have H:=i₀.isLt;omega),mg,mi,yf,dg,di,df,(fun j i=>Ne.symm (yd i j)),dz,ei,ew,ed,ey,dv,de,S0⟩
  simpa only [show 1+f-0=f+1 by omega] using OneMacroHistoryStateSevenResidual.solve WL iv iw K0 sp yg yL e state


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
