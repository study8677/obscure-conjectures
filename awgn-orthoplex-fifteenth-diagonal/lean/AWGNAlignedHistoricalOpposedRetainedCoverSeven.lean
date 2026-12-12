import AWGNAlignedHistoricalOpposedCalibratedStageSeven
import AWGNHistoryOneRetainedArbitraryHeadFinalLineSeven
import AWGNIndependentOrthogonalCons

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21000000 in
theorem aligned_historical_opposed_retained_cover_seven {m n a b e h c f : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin a→CentroidBlock m} {B : Fin b→CentroidBlock m}
    {E : Fin e→Fin (n+7)→R} {D : Fin h→Fin (n+7)→R}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B D)
    (time : ∀ t,R0.σ t=L.σ t)
    (σ : Nat→Nat) (ss : StrictSteps σ) (PA : HistoricalCompactOn L W0 ω v σ)
    (PB : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (a₀ : Fin a) (ag : ∀ i,A i∈base) (bg : ∀ i,B i∈base)
    (ai : Function.Injective A) (bi : Function.Injective B) (ab : ∀ i j,A i≠B j)
    (C : Fin (c+1)→CentroidBlock m)
    (cg : ∀ i,C i∈base) (ci : Function.Injective C) (ca : ∀ i j,C i≠A j) (cb : ∀ i j,C i≠B j)
    (cz : ∀ i,ω (C i)=0) (l : Fin (c+1)→R) (lp : ∀ i,0<l i)
    (lz : coordinates (fun i=>v (C i)) l=(fun _=>0))
    (p : SimplexCompactCovering W W0 Z o (fun D=>D∈base) C s K S v id)
    (center : p.weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o (fun D=>D∈base) C s K H Q S G fr v p))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fc : ∀ i j,F i≠C j)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ a j,RealConverges (fun t=>Z t (F a) j) (y a j))
    (sp : ∀ t,0<s t) (K0 : 0≤K) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (r : R) (rp : 0<r) (aw : PA.weight=0) (bw : PB.weight=0)
    (eq : PA.val=(fun j=> -(r*PB.val j)))
    (dim : (e+h)+c=5) :
    let J := joinVectors E D
    let T := fun i : Fin c=>v (C i.succ)
    let U := joinVectors J T
    CoordinateIndependent U → (∀ i j,dot (W0 i) (U j)=0) →
    (∀ a,dot (U a) PB.val=0) →
    (∀ a,dot (U a) p.val=0) → (∀ a b,dot (U a) (y b)=0) →
    dot PB.val p.val=0 → (∀ a,dot PB.val (y a)=0) →
    Nonempty (TwoMacroSubtargetWitness base Z F (f+1)) ∨ OneMacroTerminalSevenResidual base Z F (f+1) := by
  intro J T U ui uw uq up' uy qp qy
  let Bt := R0.withExactScheduleSix L.σ time
  let τ := fun t=>L.σ (σ t)
  have nonzero (x : Fin (n+7)→R) (g : R) (m : g+coordSize x=1) (gz : g=0) : ∃ j,x j≠0 := by
    apply Classical.byContradiction
    intro no
    have z : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>no ⟨j,e⟩))
    rw [z,gz] at m
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m
    grind only
  have an := nonzero PA.val PA.weight PA.mass aw
  have bn := nonzero PB.val PB.weight PB.mass bw
  have bp : 0<dot PB.val PB.val := by
    obtain ⟨a,an⟩ := bn
    have nn := AwgnFieldProjection.dot_self_nonneg PB.val
    apply Classical.byContradiction
    intro no
    exact an (AwgnFieldProjection.dot_self_eq_zero PB.val (by grind only) a)
  have jq : ∀ a,dot (J a) PB.val=0 := fun a=>by simpa only [U,joinVectors,Fin.addCases_left] using uq (Fin.castAdd c a)
  have ji : CoordinateIndependent J := by
    have h := independent_injective_owner_subframe U ui (Fin.castAdd c)
      (fun _ _ he=>Fin.ext (congrArg (fun a : Fin ((e+h)+c)=>a.val) he))
    simpa only [U,joinVectors,Fin.addCases_left] using h
  let V : Fin ((e+h)+1)→Fin (n+7)→R := Fin.cases PB.val J
  have vi : CoordinateIndependent V := independent_orthogonal_cons PB.val J bp ji (fun a=>(dot_comm _ _).trans (jq a))
  have rel := two_prepared_blocks_relative_score (fun t=>W (τ t)) (fun t=>Z (τ t)) o (fun D=>D∈base)
    (fun t=>s (τ t)) (fun t=>sp (τ t)) K S A B bg (fun i j=>Ne.symm (ab j i))
    (fun t=>L.θ (σ t)) (fun t=>Bt.θ (σ t))
    (fun t i=>AwgnFieldToolkit.le_of_lt (Bt.tp (σ t) i)) (fun t=>Bt.tm (σ t)) PA.block PB.block
  obtain ⟨_,act,_⟩ := aligned_historical_heads_opposed_calibrated_stage_seven L R0 time σ ss PA PB a₀ ag bg ai bi ab
    sp r rp aw bw eq an bn vi rel
  let M : Fin (a+b)→CentroidBlock m := Fin.addCases A B
  let N := joinVectors V T
  have mg i : M i∈base := Fin.addCases (motive:=fun i=>M i∈base)
    (fun j=>by simpa only [M,Fin.addCases_left] using ag j)
    (fun j=>by simpa only [M,Fin.addCases_right] using bg j) i
  have mi : Function.Injective M := fin_join_injective_disjoint A B ai bi ab
  have cm i j : C i≠M j := Fin.addCases (motive:=fun j=>C i≠M j)
    (fun j=>by simpa only [M,Fin.addCases_left] using ca i j)
    (fun j=>by simpa only [M,Fin.addCases_right] using cb i j) j
  have fm i j : F i≠M j := Fin.addCases (motive:=fun j=>F i≠M j)
    (fun j=>by simpa only [M,Fin.addCases_left] using fa i j)
    (fun j=>by simpa only [M,Fin.addCases_right] using fb i j) j
  let perm : Fin (((e+h)+1)+c)→Fin (((e+h)+c)+1) := Fin.addCases
    (Fin.cases 0 (fun a=>(Fin.castAdd c a).succ)) (fun a=>(Fin.natAdd (e+h) a).succ)
  have eqN a : N a=Fin.cases PB.val U (perm a) := by
    refine Fin.addCases (motive:=fun a=>N a=Fin.cases PB.val U (perm a)) ?_ ?_ a
    · intro a
      refine Fin.cases (motive:=fun a=>N (Fin.castAdd c a)=Fin.cases PB.val U (perm (Fin.castAdd c a))) ?_ ?_ a
      · simp only [N,V,perm,joinVectors,Fin.addCases_left,Fin.cases_zero]
      · intro a;simp only [N,V,perm,joinVectors,U,Fin.addCases_left,Fin.cases_succ]
    · intro a;simp only [N,perm,joinVectors,U,Fin.addCases_right,Fin.cases_succ]
  have permI : Function.Injective perm := by
    intro a b eq
    have val (a : Fin (((e+h)+1)+c)) : (perm a).val=a.val := by
      refine Fin.addCases (motive:=fun a=>(perm a).val=a.val) ?_ ?_ a
      · intro a
        exact Fin.cases (motive:=fun a=>(perm (Fin.castAdd c a)).val=(Fin.castAdd c a).val)
          (by simp only [perm,Fin.addCases_left,Fin.cases_zero];rfl)
          (fun a=>by simp only [perm,Fin.addCases_left,Fin.cases_succ];rfl) a
      · intro a
        simp only [perm,Fin.addCases_right,Fin.val_succ,Fin.val_natAdd]
        omega
    exact Fin.ext ((val a).symm.trans ((congrArg Fin.val eq).trans (val b)))
  have ni : CoordinateIndependent N := by
    rw [funext eqN]
    exact independent_injective_owner_subframe _ (independent_orthogonal_cons PB.val U bp ui
      (fun a=>(dot_comm _ _).trans (uq a))) perm permI
  have nw i j : dot (W0 i) (N j)=0 := by
    rw [eqN]
    exact Fin.cases (motive:=fun j=>dot (W0 i) (Fin.cases PB.val U j)=0) (PB.orthW i) (uw i) (perm j)
  have np j : dot (N j) p.val=0 := by
    rw [eqN]
    exact Fin.cases (motive:=fun j=>dot (Fin.cases PB.val U j) p.val=0) qp up' (perm j)
  have ny j i : dot (N j) (y i)=0 := by
    rw [eqN]
    exact Fin.cases (motive:=fun j=>dot (Fin.cases PB.val U j) (y i)=0) (qy i) (fun j=>uy j i) (perm j)
  exact history_one_retained_final_line_arbitrary_head_seven W W0 WL Z o s K H Q S G K0 sp fr
    M (by have k:=a₀.isLt;omega) mg mi V act C cg ci cm ω v cz l lp lz p center F fg fi fm fc y yl
    (by omega) ni nw np ny iw iv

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
