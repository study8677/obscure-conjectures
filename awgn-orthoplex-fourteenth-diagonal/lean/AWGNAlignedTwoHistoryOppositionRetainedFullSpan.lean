import AWGNPreparedMergeRetainedCoverFullSpan
import AWGNHistoryOneRetainedFinalPlaneSeven
import AWGNTwoAlignedHistoricalOpposedRetune
import AWGNThreeRayPairsExplicit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 35000000 in
theorem aligned_two_history_exact_opposition_retained_full_span {m n a b e h f vdim : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin a→CentroidBlock m} {B : Fin (b+1)→CentroidBlock m}
    {E : Fin e→Fin (n+7)→R} {D : Fin h→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B D)
    (time : ∀ t,R0.σ t=L.σ t)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (PA : HistoricalCompactOn L W0 ω v σ)
    (PB : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (apos : 0<a) (_bpos : 0<b+1)
    (ag : ∀ i,A i∈base) (bg : ∀ i,B i∈base) (ai : Function.Injective A) (bi : Function.Injective B)
    (ba : ∀ i j,B i≠A j)
    (C : Fin (vdim+1)→CentroidBlock m) (cg : ∀ i,C i∈base)
    (ca : ∀ i j,C i≠A j) (cb : ∀ i j,C i≠B j)
    (cz : ∀ i,ω (C i)=0) (l : Fin (vdim+1)→R) (lp : ∀ i,0<l i)
    (lc : coordinates (fun i=>v (C i)) l=(fun _=>0))
    (pC : SimplexCompactCovering W W0 Z o (fun D=>D∈base) C s K S v id)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fc : ∀ i j,F i≠C j)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (dim : (e+h)+1+vdim=7)
    (DI : CoordinateIndependent (joinVectors E D))
    (DW : ∀ i j,dot (W0 i) (joinVectors E D j)=0)
    (DB : ∀ i,dot (joinVectors E D i) PB.val=0)
    (DY : ∀ i j,dot (joinVectors E D i) (y j)=0)
    (yb : ∀ i,dot PB.val (y i)=0)
    (az : PA.weight=0) (bz : PB.weight=0)
    (r : R) (rp : 0<r) (opp : PA.val=(fun j=> -(r*PB.val j)))
    (Tj : ∀ i (u : Fin vdim),dot (joinVectors E D i) (v (C u.succ))=0)
    (Tb : ∀ u : Fin vdim,dot PB.val (v (C u.succ))=0)
    (CJ : ∀ i,dot (joinVectors E D i) pC.val=0) (CB : dot PB.val pC.val=0)
    (TI : CoordinateIndependent (fun u : Fin vdim=>v (C u.succ)))
    (TW : ∀ i (u : Fin vdim),dot (W0 i) (v (C u.succ))=0)
    (TY : ∀ (u : Fin vdim) i,dot (v (C u.succ)) (y i)=0)
    (TC : ∀ u : Fin vdim,dot (v (C u.succ)) pC.val=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (sp : ∀ t,0<s t)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z F (2+f)) := by
  classical
  let good := fun D=>D∈base
  let R' := R0.withExactScheduleSix L.σ time
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let α := fun t=>L.θ (σ t)
  let β := fun t=>R'.θ (σ t)
  let X := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
  let V := fun t=>coordinates (fun i=>Z (τ t) (B i)) (β t)
  let xR := fun t=>orthogonalResidual (fun j=>W (τ t) (PA.block.p j)) (PA.block.hp t) (X t)
  let vR := fun t=>orthogonalResidual (fun j=>W (τ t) (PB.block.p j)) (PB.block.hp t) (V t)
  let J := joinVectors E D
  have rel : RelativeScoreTail (fun t=>dot (X t) (V t)) (fun t=>dot (xR t) (vR t)) K :=
    two_prepared_blocks_relative_score (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t))
      (fun t=>sp (τ t)) K S A B bg ba α β (fun t j=>le_of_lt (R'.tp (σ t) j)) (fun t=>R'.tm (σ t)) PA.block PB.block
  have nonzero (g : R) (x : Fin (n+7)→R) (mass : g+coordSize x=1) (z : g=0) : ∃ i,x i≠0 := by
    apply Classical.byContradiction
    intro no
    have eq : x=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun h=>no ⟨a,h⟩))
    rw [eq,z] at mass
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mass
    grind only
  have an := nonzero _ _ PA.mass az
  have bn := nonzero _ _ PB.mass bz
  have bp : 0<dot PB.val PB.val := by
    obtain ⟨a,an⟩ := bn
    have nn := AwgnFieldProjection.dot_self_nonneg PB.val
    apply Classical.byContradiction
    intro no
    exact an (AwgnFieldProjection.dot_self_eq_zero PB.val (by grind only) a)
  let P6 := Fin.cases (motive:=fun _=>Fin (n+7)→R) PB.val J
  have P6i : CoordinateIndependent P6 :=
    independent_orthogonal_cons PB.val J bp DI (fun j=>(dot_comm _ _).trans (DB j))
  have P6w u j : dot (W0 u) (P6 j)=0 :=
    Fin.cases (motive:=fun j=>dot (W0 u) (P6 j)=0) (PB.orthW u) (DW u) j
  obtain ⟨T,θ,θp,θm,rate,probe⟩ := aligned_historical_heads_opposed_retune L R0 time σ ss PA PB ag bg ai bi
    (fun u w=>Ne.symm (ba w u)) ⟨0,apos⟩ r rp az bz opp an bn P6i rel
  let χ := fun t=>t+T
  have cs : StrictSteps χ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) T
  let ρ := fun t=>τ (χ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences τ χ ts cs
  let Lρ := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>limit_along_strict_steps u c h ρ rs
  let frρ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G ρ rs fr
  let AB := Fin.addCases (motive:=fun _=>CentroidBlock m) A B
  have abm u : good (AB u) := Fin.addCases (motive:=fun u=>good (AB u))
    (fun u=>by simpa only [AB,Fin.addCases_left] using ag u)
    (fun u=>by simpa only [AB,Fin.addCases_right] using bg u) u
  have abf i u : F i≠AB u := Fin.addCases (motive:=fun u=>F i≠AB u)
    (fun u=>by simpa only [AB,Fin.addCases_left] using fa i u)
    (fun u=>by simpa only [AB,Fin.addCases_right] using fb i u) u
  have abi : Function.Injective AB := fin_join_injective_disjoint A B ai bi (fun a b=>Ne.symm (ba b a))
  have P6y j u : dot (P6 j) (y u)=0 :=
    Fin.cases (motive:=fun j=>dot (P6 j) (y u)=0) (yb u) (fun j=>DY j u) j
  have cab u b : C u≠AB b := Fin.addCases (motive:=fun b=>C u≠AB b)
    (fun b=>by simpa only [AB,Fin.addCases_left] using ca u b)
    (fun b=>by simpa only [AB,Fin.addCases_right] using cb u b) b
  have pT a (u : Fin vdim) : dot (P6 a) (v (C u.succ))=0 :=
    Fin.cases (motive:=fun a=>dot (P6 a) (v (C u.succ))=0) (Tb u) (fun a=>Tj a u) a
  have pC' a : dot (P6 a) pC.val=0 :=
    Fin.cases (motive:=fun a=>dot (P6 a) pC.val=0) CB CJ a
  obtain ⟨out⟩ := prepared_single_merge_retained_cover_full_span frρ ω v F y
    AB abm abi C cg cab cz l lp lc (pC.rebase ρ rs) fg fi abf fc (fun i j=>Lρ _ _ (yl i j))
    P6 P6i P6w P6y dim pT pC' TI TW TY TC
    (fun i j=>Lρ _ _ (WL i j)) (fun t=>sp (ρ t))
    (fun D h=>Lρ _ _ (iw D h)) (fun D h j=>Lρ _ _ (iv D h j)) θ θp θm rate probe
  exact ⟨out.unbase rs⟩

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
