import AWGNVariableWeightedGroupTargetEnergy
import AWGNWeightedSpanningHeavyFamilyFour
import AWGNEighthTargetDotEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum OriginData IndexedRank orthogBlocks)
open AwgnFieldToolkit (le_refl)

set_option maxHeartbeats 9800000 in
theorem two_variable_macros_target_edges_energy {m d f a b : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin (a+1)→CentroidBlock m) (B : Fin (b+1)→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (am : ∀ i,A i∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (dis : ∀ i j,A i≠B j) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fi : Function.Injective F)
    (θ : Nat→Fin (a+1)→R) (β : Nat→Fin (b+1)→R)
    (θ0 : ∀ t i,0≤θ t i) (θ1 : ∀ t,finSum (θ t)=1)
    (β0 : ∀ t i,0≤β t i) (β1 : ∀ t,finSum (β t)=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let Z := centroidCodeScaled X T
    HasTargetDotEdges (f+2) (fun t=>Fin.cases (coordinates (fun i=>Z t (A i)) (θ t))
      (Fin.cases (coordinates (fun i=>Z t (B i)) (β t)) (fun i=>Z t (F i)))) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((f+2:Nat):R))*(((f+2:Nat):R))-((f+2:Nat):R))-ε≤
      orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z edges
  let sz : Fin (f+2)→Nat := Fin.cases a (Fin.cases b (fun _=>0))
  let src : (i : Fin (f+2))→Fin (sz i+1)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (sz i+1)→CentroidBlock m) A
      (Fin.cases (motive:=fun i=>Fin (sz i.succ+1)→CentroidBlock m) B (fun i _=>F i))
  let wt : Nat→(i : Fin (f+2))→Fin (sz i+1)→R := fun t=>
    Fin.cases (motive:=fun i=>Fin (sz i+1)→R) (θ t)
      (Fin.cases (motive:=fun i=>Fin (sz i.succ+1)→R) (β t) (fun _ _=>1))
  have gd i j : i≠j→∀ a b,src i a≠src j b := by
    refine Fin.cases (motive:=fun i=>i≠j→∀ a b,src i a≠src j b) ?_ ?_ i
    · refine Fin.cases (motive:=fun j=>0≠j→∀ a b,src 0 a≠src j b) (fun h=>False.elim (h rfl)) ?_ j
      intro j
      refine Fin.cases (motive:=fun j=>0≠j.succ→∀ a b,src 0 a≠src j.succ b) (fun _=>dis)
        (fun j _ a _=>Ne.symm (fa j a)) j
    · intro i
      refine Fin.cases (motive:=fun j=>i.succ≠j→∀ a b,src i.succ a≠src j b) ?_ ?_ j
      · exact Fin.cases (motive:=fun i=>i.succ≠0→∀ a b,src i.succ a≠src 0 b)
          (fun _ a b=>Ne.symm (dis b a)) (fun i _ _ b=>fa i b) i
      · intro j
        refine Fin.cases (motive:=fun i=>i.succ≠j.succ→∀ a b,src i.succ a≠src j.succ b) ?_ ?_ i
        · exact Fin.cases (motive:=fun j=>Fin.succ (0:Fin (f+1))≠j.succ→∀ a b,src (Fin.succ (0:Fin (f+1))) a≠src j.succ b)
            (fun h=>False.elim (h rfl)) (fun j _ a _=>Ne.symm (fb j a)) j
        · intro i
          exact Fin.cases (motive:=fun j=>i.succ.succ≠j.succ→∀ a b,src i.succ.succ a≠src j.succ b)
            (fun _ _ b=>fb i b) (fun j h _ _ eq=>h (congrArg (fun u : Fin f=>u.succ.succ) (fi eq))) j
  obtain ⟨r,ra,_⟩ := disjoint_dependent_group_retraction sz (by omega) src (fun i : Fin 0=>Fin.elim0 i)
    gd (fun _ _ i=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  have rr i j : r (src i j)=i := by
    have J := ra i j
    rwa [show Fin.castAdd 0 i=i from Fin.ext rfl] at J
  have sm i j : src i j∈centroidBlocks C := Fin.cases (motive:=fun i=>∀ j,src i j∈centroidBlocks C)
    am (fun i=>Fin.cases (motive:=fun i=>∀ j,src i.succ j∈centroidBlocks C) bm (fun k _=>fm k) i) i j
  have w0 t i j : 0≤wt t i j := Fin.cases (motive:=fun i=>∀ j,0≤wt t i j)
    (θ0 t) (fun i=>Fin.cases (motive:=fun i=>∀ j,0≤wt t i.succ j) (β0 t)
      (fun i j=>by change (0:R)≤1;grind only) i) i j
  have w1 t i : finSum (wt t i)=1 := Fin.cases (motive:=fun i=>finSum (wt t i)=1)
    (θ1 t) (fun i=>Fin.cases (motive:=fun i=>finSum (wt t i.succ)=1) (β1 t)
      (fun i=>by change finSum (fun _ : Fin 1=>(1:R))=1
                 simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]) i) i
  have eq t i : coordinates (fun j=>Z t (src i j)) (wt t i)=
      Fin.cases (coordinates (fun j=>Z t (A j)) (θ t))
        (Fin.cases (coordinates (fun j=>Z t (B j)) (β t)) (fun j=>Z t (F j))) i := by
    refine Fin.cases rfl (fun i=>?_) i
    refine Fin.cases rfl (fun i=>?_) i
    funext j
    change finSum (fun _ : Fin 1=>(1:R)*Z t (F i) j)=Z t (F i) j
    simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero,
      Lean.Grind.Semiring.one_mul]
  apply variable_weighted_groups_target_energy sz C full reg ho X hX T src r sm rr wt w0 w1 φ φ0 φ1
  change HasTargetDotEdges (f+2) (fun t i=>coordinates (fun j=>Z t (src i j)) (wt t i))
  simpa only [eq] using edges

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
