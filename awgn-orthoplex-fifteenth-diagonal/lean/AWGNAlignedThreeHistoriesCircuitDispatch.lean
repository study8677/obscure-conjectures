import AWGNAlignedOpposedTwoHistoryZeroThirdTerminal
import AWGNAlignedHistoryCircuitZeroAndReclock

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem aligned_three_histories_circuit_dispatch {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {v : CentroidBlock m→Fin (n+7)→R}
    (ar er : Fin 3→Nat) (A : ∀ i,Fin (ar i+1)→CentroidBlock m)
    (E : ∀ i,Fin (er i)→Fin (n+7)→R)
    (L : ∀ i,ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr (A i) (E i))
    (time : ∀ i j t,(L i).σ t=(L j).σ t)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : ∀ i,HistoricalCompactOn (L i) W0 ω v σ)
    (ag : ∀ i j,A i j∈base) (ai : ∀ i,Function.Injective (A i))
    (sep : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j a,F i≠A j a)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (sp : ∀ t,0<s t) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (dim : ∀ i j k : Fin 3,i≠j→i≠k→j≠k→(er i+er j)+1+er k=7)
    (EI : ∀ i,CoordinateIndependent (E i))
    (EW : ∀ i a b,dot (W0 a) (E i b)=0)
    (EY : ∀ i a b,dot (E i a) (y b)=0)
    (EE : ∀ i j,i≠j→∀ a b,dot (E i a) (E j b)=0)
    (EX : ∀ i j a,dot (E i a) (X j).val=0)
    (N : Fin (n+6)→Fin (n+7)→R) (NI : CoordinateIndependent N)
    (NX : ∀ i a,dot (N a) (X i).val=0)
    (cross : ∀ i j k : Fin 3,i≠j→i≠k→j≠k→
      ∀ Stage : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr
        (Fin.addCases (A i) (A j))
        (Fin.cases (motive:=fun _ : Fin ((er i+er j)+1)=>Fin (n+7)→R) (X j).val (joinVectors (E i) (E j))),
      ∀ η : Nat→Nat,StrictSteps η→∀ O : HistoricalCompactOn Stage W0 ω v η,∀ a,dot (E k a) O.val=0)
    (circ : ThreeCompactLineCircuit (fun i=>(X i).val) (fun i=>(X i).weight) y) :
    Nonempty (TwoMacroSubtargetWitness base Z F (f+2)) := by
  obtain ⟨i,j,ij,xz,yz,r,rp,opp,ext,fy⟩ := circ
  obtain ⟨k,ik,jk⟩ := (by decide : ∀ i j : Fin 3,i≠j→∃ k : Fin 3,i≠k∧j≠k) i j ij
  have jn : ∃ a,(X j).val a≠0 := by
    apply Classical.byContradiction
    intro no
    have e : (X j).val=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun e=>no ⟨a,e⟩))
    have mass := (X j).mass
    change (X j).weight=0 at yz
    rw [e,yz] at mass
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mass
    grind only
  have kz := zero_on_rank_one_orthogonal_complement N NI (X j).val (X k).val jn (NX j) (NX k)
    (ext k (Ne.symm ik) (Ne.symm jk)).2
  have pack (Stage : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr (A j) (E j))
      (eq : L j=Stage) : ∃ Y : HistoricalCompactOn Stage W0 ω v σ,
        Y.val=(X j).val ∧ Y.weight=(X j).weight := by
    cases eq
    exact ⟨X j,rfl,rfl⟩
  obtain ⟨Y,yv,yw⟩ := pack _ (ActivatedSimplexGuards.withExactScheduleSix_eq_self (L j) (L i).σ (time j i)).symm
  let J := joinVectors (E i) (E j)
  have mix (z : Fin (n+7)→R) (e : ∀ a,dot (E i a) z=0) (d : ∀ a,dot (E j a) z=0) a : dot (J a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (J a) z=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using e a)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using d a) a
  let Callback (val : Fin (n+7)→R) : Prop :=
    ∀ Stage : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr
      (Fin.addCases (A i) (A j))
      (Fin.cases (motive:=fun _ : Fin ((er i+er j)+1)=>Fin (n+7)→R) val (joinVectors (E i) (E j))),
      ∀ η : Nat→Nat,StrictSteps η→∀ O : HistoricalCompactOn Stage W0 ω v η,∀ a,dot (E k a) O.val=0
  have cb : Callback Y.val := Eq.mp (congrArg Callback yv.symm) (cross i j k ij ik jk)
  exact aligned_opposed_two_history_zero_third_terminal (L i) (L j) (L k) (time j i) (time k i) σ ss
    (X i) Y (X k) kz (ag i) (ag j) (ag k) (ai i) (ai j) (ai k) (sep i j ij) (sep i k ik) (sep j k jk)
    F fg fi (fa · i) (fa · j) (fa · k) y yl sp WL iw iv xz (yw.trans yz) r rp
    (fun a=>by rw [yv];exact opp a) (dim i j k ij ik jk)
    (AwgnFieldProjection.independent_orthogonal_join _ _ (EI i) (EI j) (EE i j ij))
    (fun a b=>(dot_comm _ _).trans (mix _ (fun x=>(dot_comm _ _).trans (EW i a x))
      (fun x=>(dot_comm _ _).trans (EW j a x)) b))
    (fun a b=>mix _ (EY i · b) (EY j · b) a) (fun a=>by rw [yv];exact mix _ (EX i j) (EX j j) a)
    (fun a b=>mix _ (EE i k ik · b) (EE j k jk · b) a)
    (EI k) (EW k) (EY k) (fun a=>by rw [yv];exact (fy a).2)
    (fun a=>by rw [yv];exact (dot_comm _ _).trans (EX k j a))
    cb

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
