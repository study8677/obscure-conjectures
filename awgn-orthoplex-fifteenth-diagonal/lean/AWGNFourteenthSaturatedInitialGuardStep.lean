import AWGNFourteenthVariableTailNormalFrame
import AWGNPreparedFamilySaturatedGuardStep
import AWGNAppendGuardFamilySizedWitness

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 17500000 in
theorem FourteenthLowFamilyLabelsSevenResidual.saturated_initial_guard_step
    {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (rank : B.a+B.b=7)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (B.q+f)) ∨
    ∃ (a : Nat) (i : Fin B.q) (D : Fin a→Fin B.b) (r : Fin a→R),
      1≤a ∧ a≤B.b ∧ (P.cov i).pk.weight=0 ∧ Function.Injective D ∧ (∀ j,0<r j) ∧
      (P.cov i).pk.val=(fun j=> -(coordinates (fun z=>v (B.D (D z))) r j)) ∧
      (∀ j,j≠i→dot (P.cov i).pk.val (P.cov j).pk.val=0 ∧ (∀ a,dot (v (B.D (D a))) (P.cov j).pk.val=0)) ∧
      (∀ j,(∀ a,D a≠j)→dot (P.cov i).pk.val (v (B.D j))=0 ∧ (∀ a,dot (v (B.D (D a))) (v (B.D j))=0)) ∧
      (∀ j,dot (P.cov i).pk.val (y j)=0 ∧ (∀ a,dot (v (B.D (D a))) (y j)=0)) := by
  classical
  obtain ⟨N,Ni,Nc,Nd,Ny⟩ := B.variable_tail_normal_frame P y yl
  let good := fun D=>D∈base
  let F := Fin.addCases (motive:=fun _=>CentroidBlock m) B.D B.F
  let p := fun i=>(P.cov i).pk
  have fg i : good (F i) := Fin.addCases (motive:=fun i=>good (F i))
    (fun i=>by simpa only [F,Fin.addCases_left] using B.dm i)
    (fun i=>by simpa only [F,Fin.addCases_right] using B.fm i) i
  have fa i j : ∀ a,F i≠B.A j a := Fin.addCases (motive:=fun i=>∀ a,F i≠B.A j a)
    (fun i a=>by simpa only [F,Fin.addCases_left] using B.da i j a)
    (fun i a=>by simpa only [F,Fin.addCases_right] using B.fa i j a) i
  have fi : Function.Injective F := fin_join_injective_disjoint _ _ B.di B.fi B.df
  have cap t i j (ne : i≠j) : dot (Z t (F i)) (Z t (F j))≤K :=
    P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (fg i) (fg j) (fun e=>ne (fi e))
  have dn (d : Fin B.b) : ∃ a,v (B.D d) a≠0 := by
    apply Classical.byContradiction
    intro no
    let c : Fin B.b→R := fun a=>if a=d then 1 else 0
    have ze a : v (B.D d) a=0 := Classical.byContradiction (fun e=>no ⟨a,e⟩)
    have co a : finSum (fun j=>c j*v (B.D j) a)=0 := by
      have eq : (fun j=>c j*v (B.D j) a)=(fun _=>0) := by
        funext j
        by_cases hd : j=d
        · subst j;rw [ze,AwgnFieldToolkit.mul_zero]
        · simp only [c,hd,ite_false,AwgnFieldToolkit.zero_mul]
      rw [eq,AwgnFieldProjection.finSum_zero]
    have e := B.dd c co d
    simp only [c,ite_true] at e
    grind only
  rcases prepared_family_saturated_guard_step B.k P.W Z P.o good s K P.S id (fun t=>Nat.lt_succ_self t) sp
    B.A B.am B.dis (fun t i=>(p i).α t) (fun t i j=>le_of_lt ((p i).ap t j)) (fun t i=>(p i).am t)
    (fun i=>(p i).asPrepared sp) B.D B.F fg fa cap (fun i=>(p i).val) (fun i=>(p i).weight)
    (fun i=>physical_covering_val_nonzero_of_weight_zero (p i)) y yl (fun d=>v (B.D d)) dn
    (fun d=>B.dz d ▸ P.iw _ (B.dm d)) (fun d=>P.iv _ (B.dm d)) (by omega) B.dd N Ni
    (fun i j=>Nc j i) (fun i j=>Ny j i) (fun i j=>Nd j i) (fun i=>(p i).weightL) (fun i=>(p i).valL)
    with edges|route
  · have ff t : (fun i=>Z t (F i))=Fin.addCases (fun i=>Z t (B.D i)) (fun i=>Z t (B.F i)) := by
      funext i
      exact Fin.addCases (motive:=fun i=>Z t (F i)=Fin.addCases (motive:=fun _=>Fin (n+7)→R)
        (fun i=>Z t (B.D i)) (fun i=>Z t (B.F i)) i)
        (fun _=>by simp only [F,Fin.addCases_left]) (fun _=>by simp only [F,Fin.addCases_right]) i
    change HasTargetDotEdges (B.q+f) (fun t=>Fin.addCases
      (fun i=>coordinates (fun a=>Z t (B.A i a)) ((p i).α t)) (fun i=>Z t (F i))) at edges
    exact Or.inl (append_guard_family_sized_witness B.k good Z B.F B.A B.D B.am B.dm B.da B.di B.dis
      (fun i a k=>Ne.symm (B.fa k i a)) B.df id (fun t=>Nat.lt_succ_self t) (fun t i=>(p i).α t)
      (fun t i j=>le_of_lt ((p i).ap t j)) (fun t i=>(p i).am t) (by simpa only [id,ff] using edges))
  · exact Or.inr route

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
