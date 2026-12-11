import AWGNCompactLineAtMostOneEnergy
import AWGNWeightedSpanningHeavyFamilyFour
import AWGNEighthTargetDotEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum OriginData IndexedRank orthogBlocks)
open AwgnFieldToolkit (le_refl)

set_option maxHeartbeats 9800000 in
theorem two_mixed_macros_target_edges_energy {m d f : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin 4→CentroidBlock m) (B : Fin 2→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (am : ∀ i,A i∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (dis : ∀ i j,A i≠B j) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fi : Function.Injective F)
    (θ : Nat→Fin 4→R) (β : Nat→Fin 2→R)
    (θ0 : ∀ t i,0≤θ t i) (θ1 : ∀ t,finSum (θ t)=1)
    (β0 : ∀ t i,0≤β t i) (β1 : ∀ t,finSum (β t)=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let Z := centroidCodeScaled X T
    HasTargetDotEdges (f+2) (fun t=>Fin.cases (coordinates (fun i=>Z t (A i)) (θ t))
      (Fin.cases (coordinates (fun i=>Z t (B i)) (β t)) (fun i=>Z t (F i)))) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((f+2:Nat):R))*(((f+2:Nat):R))-((f+2:Nat):R))-ε≤
      orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z edges
  let pd : Fin 4→Fin 2 := fun i=>Fin.addCases (motive:=fun _=>Fin 2) id (fun _ : Fin 2=>0) i
  let G : Fin 2→Fin 4→CentroidBlock m := Fin.cases A (fun _ : Fin 1=>fun i=>B (pd i))
  have gd i j (ne : i≠j) a b : G i a≠G j b := by
    revert ne
    refine Fin.cases ?_ (fun i=>?_) i
    · refine Fin.cases (fun h=>False.elim (h rfl)) (fun j _=>dis a (pd b)) j
    · refine Fin.cases (fun _=>Ne.symm (dis b (pd a))) (fun j ne=>?_) j
      exact False.elim (ne (congrArg Fin.succ (Subsingleton.elim i j)))
  have fG i j k : G i j≠F k := Fin.cases (Ne.symm (fa k j)) (fun _=>Ne.symm (fb k (pd j))) i
  obtain ⟨r,rg,rf⟩ := disjoint_dependent_group_retraction (fun _ : Fin 2=>3) (by decide) G F gd fG (fun _ _ h=>fi h)
  let mp (i : Fin (2+f)) : Fin (f+2) := Fin.addCases (motive:=fun _=>Fin (f+2))
    (fun a=>Fin.cases 0 (fun _ : Fin 1=>(0:Fin (f+1)).succ) a)
    (fun b=>b.succ.succ) i
  let r' := fun D=>mp (r D)
  let src : Fin (f+2)→Fin 4→CentroidBlock m :=
    Fin.cases A (Fin.cases (fun j=>B (pd j)) (fun i _=>F i))
  let uB : Nat→Fin 4→R := fun t i=>Fin.addCases (motive:=fun _=>R) (β t) (fun _ : Fin 2=>0) i
  let uF : Fin 4→R := fun i=>if i=0 then 1 else 0
  let w : Nat→Fin (f+2)→Fin 4→R := fun t=>Fin.cases (θ t) (Fin.cases (uB t) (fun _=>uF))
  have rr i j : r' (src i j)=i := by
    refine Fin.cases ?_ (fun i=>?_) i
    · change mp (r (A j))=0
      have H := rg (0:Fin 2) j
      change r (A j)=Fin.castAdd f 0 at H
      rw [H]
      simp only [mp,Fin.addCases_left,Fin.cases_zero]
    · refine Fin.cases ?_ (fun i=>?_) i
      · change mp (r (B (pd j)))=(0:Fin (f+1)).succ
        have H := rg (1:Fin 2) j
        change r (B (pd j))=Fin.castAdd f 1 at H
        rw [H]
        simp only [mp,Fin.addCases_left]
        rfl
      · change mp (r (F i))=i.succ.succ
        rw [rf]
        simp only [mp,Fin.addCases_right]
  have sm i j : src i j∈centroidBlocks C := Fin.cases (am j) (fun i=>Fin.cases (bm (pd j)) (fun k=>fm k) i) i
  have w0 t i j : 0≤w t i j := by
    refine Fin.cases (θ0 t j) (fun i=>?_) i
    refine Fin.cases ?_ (fun k=>?_) i
    · refine Fin.addCases (m:=2) (n:=2) (motive:=fun j=>0≤uB t j)
        (fun j=>by simpa only [uB,Fin.addCases_left] using β0 t j)
        (fun j=>by simp only [uB,Fin.addCases_right];exact le_refl) j
    · change 0≤uF j
      unfold uF;split <;> grind only
  have w1 t i : finSum (w t i)=1 := by
    refine Fin.cases (θ1 t) (fun i=>?_) i
    refine Fin.cases ?_ (fun k=>?_) i
    · change finSum (uB t)=1
      rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=2)]
      simp only [uB,Fin.addCases_left,Fin.addCases_right,β1,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
    · change finSum uF=1
      exact AwgnFieldProjection.finSum_single (fun _ : Fin 4=>(1:R)) 0
  have eq t i : coordinates (fun j=>Z t (src i j)) (w t i)=
      Fin.cases (coordinates (fun j=>Z t (A j)) (θ t))
        (Fin.cases (coordinates (fun j=>Z t (B j)) (β t)) (fun j=>Z t (F j))) i := by
    refine Fin.cases rfl (fun i=>?_) i
    refine Fin.cases ?_ (fun i=>?_) i
    · funext j
      unfold coordinates
      rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=2)]
      simp only [src,w,uB,pd,Fin.cases_succ,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right,id,
        AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
    · funext j
      change finSum (fun k=>uF k*Z t (F i) j)=Z t (F i) j
      have E : (fun k=>uF k*Z t (F i) j)=(fun k=>if k=0 then Z t (F i) j else 0) := by
        funext k;unfold uF;split <;> grind only
      rw [E,AwgnFieldProjection.finSum_single]
  exact target_dot_edges_physical_energy (by decide : 0<4) C full reg ho X hX T src r' rr sm w w0 w1 φ φ0 φ1
    (by change HasTargetDotEdges (f+2) (fun t i=>coordinates (fun j=>Z t (src i j)) (w t i)); simpa only [eq] using edges)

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
