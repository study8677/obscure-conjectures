import AWGNAlignedCalibratedStageZeroRetainedFullSpan
import AWGNAlignedHistoricalOpposedCalibratedStageSeven
import AWGNIndependentOrthogonalCons

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem aligned_opposed_two_history_zero_third_terminal {m n a b c e h g f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {v : CentroidBlock m→Fin (n+7)→R}
    {A : Fin (a+1)→CentroidBlock m} {B : Fin (b+1)→CentroidBlock m} {C : Fin (c+1)→CentroidBlock m}
    {E : Fin e→Fin (n+7)→R} {D : Fin h→Fin (n+7)→R} {T : Fin g→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B D)
    (U : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr C T)
    (time : ∀ t,R0.σ t=L.σ t) (tc : ∀ t,U.σ t=L.σ t)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L W0 ω v σ)
    (Y : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (V : HistoricalCompactOn U W0 ω v σ) (vz : V.val=(fun _=>0))
    (ag : ∀ j,A j∈base) (bg : ∀ j,B j∈base) (cg : ∀ j,C j∈base)
    (ai : Function.Injective A) (bi : Function.Injective B) (ci : Function.Injective C)
    (ab : ∀ i j,A i≠B j) (ac : ∀ i j,A i≠C j) (bc : ∀ i j,B i≠C j)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fc : ∀ i j,F i≠C j)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (sp : ∀ t,0<s t) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (xz : X.weight=0) (yz : Y.weight=0) (r : R) (rp : 0<r) (opp : ∀ j,X.val j+r*Y.val j=0)
    (dim : (e+h)+1+g=7)
    (JI : CoordinateIndependent (joinVectors E D))
    (JW : ∀ i j,dot (W0 i) (joinVectors E D j)=0)
    (JY : ∀ i j,dot (joinVectors E D i) (y j)=0)
    (JH : ∀ i,dot (joinVectors E D i) Y.val=0)
    (JT : ∀ i j,dot (joinVectors E D i) (T j)=0)
    (TI : CoordinateIndependent T) (TW : ∀ i j,dot (W0 i) (T j)=0)
    (TY : ∀ i j,dot (T i) (y j)=0)
    (hy : ∀ i,dot Y.val (y i)=0) (ht : ∀ i,dot Y.val (T i)=0)
    (cross : ∀ U' : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr
        (Fin.addCases A B) (Fin.cases (motive:=fun _ : Fin ((e+h)+1)=>Fin (n+7)→R) Y.val (joinVectors E D)),
      ∀ η : Nat→Nat,StrictSteps η→∀ O : HistoricalCompactOn U' W0 ω v η,
        ∀ a,dot (T a) O.val=0) :
    Nonempty (TwoMacroSubtargetWitness base Z F (f+2)) := by
  let R' := R0.withExactScheduleSix L.σ time
  let τ := fun t=>L.σ (σ t)
  have nonzero (v : Fin (n+7)→R) (g : R) (mass : g+coordSize v=1) (gz : g=0) : ∃ j,v j≠0 := by
    apply Classical.byContradiction
    intro no
    have eq0 : v=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>no ⟨j,e⟩))
    rw [eq0,gz] at mass
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mass
    grind only
  have nx := nonzero X.val X.weight X.mass xz
  have ny := nonzero Y.val Y.weight Y.mass yz
  have hp : 0<dot Y.val Y.val := by
    obtain ⟨j,hj⟩ := ny
    have nn := AwgnFieldProjection.dot_self_nonneg Y.val
    apply Classical.byContradiction
    intro no
    exact hj (AwgnFieldProjection.dot_self_eq_zero Y.val (by grind only) j)
  let I : Fin ((e+h)+1)→Fin (n+7)→R := Fin.cases Y.val (joinVectors E D)
  have ii : CoordinateIndependent I := independent_orthogonal_cons Y.val _ hp JI (fun j=>(dot_comm _ _).trans (JH j))
  have iw' i j : dot (W0 i) (I j)=0 := Fin.cases (motive:=fun j=>dot (W0 i) (I j)=0) (Y.orthW i) (JW i) j
  have iy' i j : dot (I i) (y j)=0 := Fin.cases (motive:=fun i=>dot (I i) (y j)=0) (hy j) (JY · j) i
  have it i j : dot (I i) (T j)=0 := Fin.cases (motive:=fun i=>dot (I i) (T j)=0) (ht j) (JT · j) i
  have eq : X.val=(fun j=> -(r*Y.val j)) := funext (fun j=>awgn_add_eq_zero_negative _ _ (opp j))
  have rel := two_prepared_blocks_relative_score (fun t=>W (τ t)) (fun t=>Z (τ t)) o
    (fun D=>D∈base) (fun t=>s (τ t)) (fun t=>sp (τ t)) K S A B bg
    (fun i j=>Ne.symm (ab j i)) (fun t=>L.θ (σ t)) (fun t=>R'.θ (σ t))
    (fun t i=>AwgnFieldToolkit.le_of_lt (R'.tp (σ t) i)) (fun t=>R'.tm (σ t)) X.block Y.block
  obtain ⟨N,Stage,clk⟩ := aligned_historical_heads_opposed_calibrated_stage_seven L R0 time σ ss X Y 0 ag bg ai bi ab
    sp r rp xz yz eq nx ny ii rel
  let τ' := fun t=>t+N
  have ts : StrictSteps τ' := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) N
  have tm t : Stage.σ t=U.σ (σ (τ' t)) := (clk t).trans (tc (σ (τ' t))).symm
  let M := Fin.addCases (motive:=fun _=>CentroidBlock m) A B
  have mg j : M j∈base := Fin.addCases (motive:=fun j=>M j∈base)
    (fun j=>by simpa only [M,Fin.addCases_left] using ag j)
    (fun j=>by simpa only [M,Fin.addCases_right] using bg j) j
  have mi : Function.Injective M := fin_join_injective_disjoint A B ai bi ab
  have sep C' (ca : ∀ a,C'≠A a) (cb : ∀ b,C'≠B b) j : C'≠M j :=
    Fin.addCases (motive:=fun j=>C'≠M j)
      (fun j=>by simpa only [M,Fin.addCases_left] using ca j)
      (fun j=>by simpa only [M,Fin.addCases_right] using cb j) j
  exact aligned_calibrated_stage_zero_retained_full_span Stage U σ τ' ss ts tm V vz
    (by omega) (Nat.zero_lt_succ _) mg mi cg ci (fun j c=>Ne.symm (sep _ (fun a=>Ne.symm (ac a c)) (fun b=>Ne.symm (bc b c)) j))
    F fg fi (fun i=>sep _ (fa i) (fb i)) fc y yl sp WL iw iv dim ii iw' iy' TI TW TY it (cross Stage)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
