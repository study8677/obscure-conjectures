import AWGNEighthTargetDotEnergy
import AWGNWeightedSpanningHeavyFamilyFour

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum OriginData IndexedRank orthogBlocks)

set_option maxHeartbeats 6200000 in
theorem mixed_first_four_atom_antipodal_family_energy {m d f k : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin 4→CentroidBlock m) (B : Fin k→Fin 2→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (am : ∀ i,A i∈centroidBlocks C) (bm : ∀ i j,B i j∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (ab : ∀ i j l,A i≠B j l) (af : ∀ i j,A i≠F j) (bf : ∀ i j l,B i j≠F l)
    (bb : ∀ i j,i≠j→∀ a b,B i a≠B j b) (ff : Function.Injective F)
    (θ : Nat→Fin 4→R) (β : Nat→Fin k→Fin 2→R)
    (θ0 : ∀ t i,0≤θ t i) (θ1 : ∀ t,finSum (θ t)=1)
    (β0 : ∀ t i j,0≤β t i j) (β1 : ∀ t i,finSum (β t i)=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let Z := centroidCodeScaled X T
    HasTargetDotEdges ((k+f)+1) (fun t=>Fin.cases (coordinates (fun i=>Z t (A i)) (θ t))
      (Fin.addCases (fun i=>coordinates (fun j=>Z t (B i j)) (β t i)) (fun i=>Z t (F i)))) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*(((((k+f)+1:Nat):R))*((((k+f)+1:Nat):R))-(((k+f)+1:Nat):R))-ε≤
      orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z edges
  let pd : Fin 4→Fin 2 := fun i=>Fin.addCases (motive:=fun _=>Fin 2) id (fun _ : Fin 2=>0) i
  let src : Fin ((k+f)+1)→Fin 4→CentroidBlock m :=
    Fin.cases A (Fin.addCases (fun i j=>B i (pd j)) (fun i _=>F i))
  let bt : Nat→Fin k→Fin 4→R := fun t i j=>Fin.addCases (motive:=fun _=>R) (β t i) (fun _ : Fin 2=>0) j
  let ft : Fin 4→R := fun j=>if j=0 then 1 else 0
  let wt : Nat→Fin ((k+f)+1)→Fin 4→R := fun t=>Fin.cases (θ t) (Fin.addCases (bt t) (fun _=>ft))
  have dis i j : i≠j→∀ a b,src i a≠src j b := by
    refine Fin.cases (motive:=fun i=>i≠j→∀ a b,src i a≠src j b) ?_ ?_ i
    · refine Fin.cases (motive:=fun j=>0≠j→∀ a b,src 0 a≠src j b)
        (fun ne=>False.elim (ne rfl)) (fun j _=>?_) j
      exact Fin.addCases (motive:=fun j=>∀ a b,src 0 a≠src j.succ b) (fun j a b=>by simpa only [src,Fin.cases_zero,Fin.cases_succ,Fin.addCases_left] using ab a j (pd b)) (fun j a _=>by simpa only [src,Fin.cases_zero,Fin.cases_succ,Fin.addCases_right] using af a j) j
    · intro i
      refine Fin.cases (motive:=fun j=>i.succ≠j→∀ a b,src i.succ a≠src j b) (fun _=>?_) (fun j=>?_) j
      · exact Fin.addCases (motive:=fun i=>∀ a b,src i.succ a≠src 0 b) (fun i a b=>by simpa only [src,Fin.cases_zero,Fin.cases_succ,Fin.addCases_left] using Ne.symm (ab b i (pd a)))
          (fun i _ b=>by simpa only [src,Fin.cases_zero,Fin.cases_succ,Fin.addCases_right] using Ne.symm (af b i)) i
      · refine Fin.addCases (motive:=fun i=>i.succ≠j.succ→∀ a b,src i.succ a≠src j.succ b) ?_ ?_ i
        · intro i
          exact Fin.addCases (motive:=fun j=>(Fin.castAdd f i).succ≠j.succ→∀ a b,src (Fin.castAdd f i).succ a≠src j.succ b)
            (fun j ne a b=>by simpa only [src,Fin.cases_succ,Fin.addCases_left] using (
              bb i j (fun E=>ne (congrArg (fun i : Fin k=>(Fin.castAdd f i).succ) E)) (pd a) (pd b)))
            (fun j _ a _=>by simpa only [src,Fin.cases_succ,Fin.addCases_left,Fin.addCases_right] using bf i (pd a) j) j
        · intro i
          exact Fin.addCases (motive:=fun j=>(Fin.natAdd k i).succ≠j.succ→∀ a b,src (Fin.natAdd k i).succ a≠src j.succ b)
            (fun j _ _ b=>by simpa only [src,Fin.cases_succ,Fin.addCases_left,Fin.addCases_right] using Ne.symm (bf j (pd b) i))
            (fun j ne _ _ E=>by
              simp only [src,Fin.cases_succ,Fin.addCases_right] at E
              exact ne (congrArg (fun i : Fin f=>(Fin.natAdd k i).succ) (ff E))) j
  obtain ⟨rt,rr,_⟩ := disjoint_dependent_group_retraction (fun _ : Fin ((k+f)+1)=>3) (by omega) src (fun i : Fin 0=>Fin.elim0 i)
    dis (fun _ _ i=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  have r i j : rt (src i j)=i := by
    have H := rr i j
    rwa [show Fin.castAdd 0 i=i from Fin.ext rfl] at H
  have mem i j : src i j∈centroidBlocks C := by
    refine Fin.cases (motive:=fun i=>∀ j,src i j∈centroidBlocks C) am ?_ i j
    exact fun i=>Fin.addCases (motive:=fun i=>∀ j,src i.succ j∈centroidBlocks C) (fun i j=>by simpa only [src,Fin.cases_succ,Fin.addCases_left] using bm i (pd j)) (fun i _=>by simpa only [src,Fin.cases_succ,Fin.addCases_right] using fm i) i
  have b0 t i j : 0≤bt t i j :=
    Fin.addCases (m:=2) (n:=2) (motive:=fun j=>0≤bt t i j)
      (fun j=>by simpa only [bt,Fin.addCases_left] using β0 t i j)
      (fun j=>by simp only [bt,Fin.addCases_right];exact AwgnFieldToolkit.le_refl) j
  have b1 t i : finSum (bt t i)=1 := by
    rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=2)]
    simp only [bt,Fin.addCases_left,Fin.addCases_right,β1,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
  have f0 j : 0≤ft j := by unfold ft;split <;> grind only
  have f1 : finSum ft=1 := AwgnFieldProjection.finSum_single (fun _ : Fin 4=>(1:R)) 0
  have w0 t i j : 0≤wt t i j :=
    Fin.cases (motive:=fun i=>0≤wt t i j) (θ0 t j)
      (fun i=>Fin.addCases (motive:=fun i=>0≤wt t i.succ j) (fun a=>by simpa only [wt,Fin.cases_succ,Fin.addCases_left] using b0 t a j)
        (fun _=>by simpa only [wt,Fin.cases_succ,Fin.addCases_right] using f0 j) i) i
  have w1 t i : finSum (wt t i)=1 :=
    Fin.cases (motive:=fun i=>finSum (wt t i)=1) (θ1 t)
      (fun i=>Fin.addCases (motive:=fun i=>finSum (wt t i.succ)=1)
        (fun a=>by simpa only [wt,Fin.cases_succ,Fin.addCases_left] using b1 t a)
        (fun _=>by simpa only [wt,Fin.cases_succ,Fin.addCases_right] using f1) i) i
  have VB t b : coordinates (fun j=>Z t (B b (pd j))) (bt t b)=coordinates (fun j=>Z t (B b j)) (β t b) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=2)]
    simp only [bt,pd,Fin.addCases_left,Fin.addCases_right,id,AwgnFieldToolkit.zero_mul,
      AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
  have VF t b : coordinates (fun _ : Fin 4=>Z t (F b)) ft=Z t (F b) := by
    funext j
    unfold coordinates
    have V : (fun k=>ft k*Z t (F b) j)=(fun k=>if k=0 then Z t (F b) j else 0) := by
      funext k;unfold ft;split <;> grind only
    rw [V,AwgnFieldProjection.finSum_single]
  have eq t i : coordinates (fun j=>Z t (src i j)) (wt t i)=
      Fin.cases (coordinates (fun j=>Z t (A j)) (θ t))
        (Fin.addCases (fun i=>coordinates (fun j=>Z t (B i j)) (β t i)) (fun i=>Z t (F i))) i := by
    refine Fin.cases rfl (fun i=>?_) i
    refine Fin.addCases (motive:=fun i=>coordinates (fun j=>Z t (src i.succ j)) (wt t i.succ)=
      Fin.cases (coordinates (fun j=>Z t (A j)) (θ t)) (Fin.addCases
        (fun i=>coordinates (fun j=>Z t (B i j)) (β t i)) (fun i=>Z t (F i))) i.succ) ?_ ?_ i
    · intro a;simpa only [src,wt,Fin.cases_succ,Fin.addCases_left] using VB t a
    · intro b;simpa only [src,wt,Fin.cases_succ,Fin.addCases_right] using VF t b
  apply target_dot_edges_physical_energy (by decide : 0<4) C full reg ho X hX T src rt r mem wt w0 w1 φ φ0 φ1
  change HasTargetDotEdges ((k+f)+1) (fun t i=>coordinates (fun j=>Z t (src i j)) (wt t i))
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
