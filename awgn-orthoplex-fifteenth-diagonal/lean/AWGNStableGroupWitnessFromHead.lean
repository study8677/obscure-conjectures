import AWGNStableGroupsAfterLastGuard
import AWGNTargetHeadTailReindex
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnBisection (StrictSteps)
set_option maxHeartbeats 5000000 in
theorem stable_group_witness_from_head {m d f a k : Nat} (b : Fin k→Nat)
    (good : CentroidBlock m→Prop) (Z : Nat→CentroidBlock m→Fin d→R)
    (F : Fin f→CentroidBlock m)
    (A : Fin (a+1)→CentroidBlock m) (B : (i : Fin k)→Fin (b i+1)→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i j,good (B i j))
    (ab : ∀ i j k,A i≠B j k) (bb : ∀ i j,i≠j→∀ a b,B i a≠B j b)
    (af : ∀ i j,A i≠F j) (bf : ∀ i j k,B i j≠F k)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (α : Nat→Fin (a+1)→R) (β : Nat→(i : Fin k)→Fin (b i+1)→R)
    (αp : ∀ t j,0≤α t j) (αm : ∀ t,finSum (α t)=1)
    (βp : ∀ t i j,0≤β t i j) (βm : ∀ t i,finSum (β t i)=1)
    (ed : HasTargetDotEdges ((k+f)+1) (fun t=>Fin.cases
      (coordinates (fun j=>Z (σ t) (A j)) (α t))
      (Fin.addCases (fun i=>coordinates (fun j=>Z (σ t) (B i j)) (β t i)) (fun i=>Z (σ t) (F i))))) :
    Nonempty (StableGroupTargetWitness (k+1) good Z F) := by
  let b' : Fin (k+1)→Nat := Fin.cases a b
  let A' : (i : Fin (k+1))→Fin (b' i+1)→CentroidBlock m := Fin.cases (motive:=fun i=>Fin (b' i+1)→CentroidBlock m) A B
  let α' : Nat→(i : Fin (k+1))→Fin (b' i+1)→R := fun t=>Fin.cases (motive:=fun i=>Fin (b' i+1)→R) (α t) (β t)
  have ag' i : ∀ j,good (A' i j) := Fin.cases (motive:=fun i=>∀ j,good (A' i j)) ag bg i
  have af' i : ∀ j k,A' i j≠F k := Fin.cases (motive:=fun i=>∀ j k,A' i j≠F k) af bf i
  have aa' i j (ne : i≠j) : ∀ u w,A' i u≠A' j w := by
    revert ne
    refine Fin.cases (motive:=fun i=>i≠j→∀ u w,A' i u≠A' j w) ?_ ?_ i
    · exact Fin.cases (motive:=fun j=>0≠j→∀ u w,A' 0 u≠A' j w)
        (fun h=>(h rfl).elim) (fun j _ u w=>ab u j w) j
    · intro i
      exact Fin.cases (motive:=fun j=>i.succ≠j→∀ u w,A' i.succ u≠A' j w)
        (fun _ u w=>Ne.symm (ab w i u)) (fun j h=>bb i j (fun e=>h (congrArg Fin.succ e))) j
  have αp' t i : ∀ j,0≤α' t i j := Fin.cases (motive:=fun i=>∀ j,0≤α' t i j) (αp t) (βp t) i
  have αm' t i : finSum (α' t i)=1 := Fin.cases (motive:=fun i=>finSum (α' t i)=1) (αm t) (βm t) i
  have eq : ((k+f)+1)=k+1+f := by omega
  have family t : (fun i=>coordinates (fun j=>Z (σ t) (A' i j)) (α' t i)) =
      Fin.cases (coordinates (fun j=>Z (σ t) (A j)) (α t)) (fun i=>coordinates (fun j=>Z (σ t) (B i j)) (β t i)) := by
    funext i
    refine Fin.cases (motive:=fun i=>coordinates (fun j=>Z (σ t) (A' i j)) (α' t i)=
      Fin.cases (coordinates (fun j=>Z (σ t) (A j)) (α t)) (fun i=>coordinates (fun j=>Z (σ t) (B i j)) (β t i)) i) rfl (fun _=>rfl) i
  let M : Nat→Fin (k+1+f)→Fin d→R := fun t=>Fin.addCases
    (fun i=>coordinates (fun j=>Z (σ t) (A' i j)) (α' t i)) (fun j=>Z (σ t) (F j))
  have edCast : HasTargetDotEdges ((k+f)+1) (fun t i=>M t (Fin.cast eq i)) := by
    simpa only [M,family,first_group_then_tail] using ed
  have eo := (target_edges_cardinality_cast eq M).mp edCast
  exact ⟨⟨σ,ss,b',A',ag',aa',af',α',αp',αm',by simpa only [eq] using eo⟩⟩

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
