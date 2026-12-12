import AWGNAlignedThreeHistoriesCircuitDispatch
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem aligned_three_histories_complete_line {m n f : Nat}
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
    (NY : ∀ i a,dot (N a) (y i)=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z F (f+2)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z F (f+2)) := by
  have pack (i : Fin 3) (Stage : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr (A i) (E i))
      (eq : L i=Stage) : ∃ Y : HistoricalCompactOn Stage W0 ω v σ,
        Y.val=(X i).val ∧ Y.weight=(X i).weight := by
    cases eq
    exact ⟨X i,rfl,rfl⟩
  obtain ⟨B,bv,bw⟩ := pack 1 _ (ActivatedSimplexGuards.withExactScheduleSix_eq_self (L 1) (L 0).σ (time 1 0)).symm
  obtain ⟨C,cv,cw⟩ := pack 2 _ (ActivatedSimplexGuards.withExactScheduleSix_eq_self (L 2) (L 0).σ (time 2 0)).symm
  rcases aligned_three_histories_line (L 0) (L 1) (time 1 0) σ ss (X 0) B (L 2) (time 2 0) C
      (ag 0) (ag 1) (ag 2) (sep 0 1 (by decide)) (sep 0 2 (by decide)) (sep 1 2 (by decide))
      sp F fg fi (fa · 0) (fa · 1) (fa · 2) y yl N NI (NX 0)
      (fun a=>by rw [bv];exact NX 1 a) (fun a=>by rw [cv];exact NX 2 a) NY with win|circ
  · exact Or.inl win
  · apply Or.inr
    apply aligned_three_histories_circuit_dispatch ar er A E L time σ ss X ag ai sep F fg fi fa y yl
      sp WL iw iv dim EI EW EY EE EX N NI NX cross
    have vv : Fin.cases (X 0).val (Fin.cases B.val (fun _ : Fin 1=>C.val))=(fun i=>(X i).val) := by
      funext j
      rcases (by decide : ∀ j : Fin 3,j=0∨j=1∨j=2) j with rfl|rfl|rfl
      · rfl
      · exact bv
      · exact cv
    have ww : Fin.cases (X 0).weight (Fin.cases B.weight (fun _ : Fin 1=>C.weight))=(fun i=>(X i).weight) := by
      funext j
      rcases (by decide : ∀ j : Fin 3,j=0∨j=1∨j=2) j with rfl|rfl|rfl
      · rfl
      · exact bw
      · exact cw
    rw [vv,ww] at circ
    exact circ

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
