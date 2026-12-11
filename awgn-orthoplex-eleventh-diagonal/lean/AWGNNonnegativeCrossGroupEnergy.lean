import AWGNWeightedSpanningHeavyFamily

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 1500000 in
/-- Variable-size heavy source groups and singleton finite receivers. -/
theorem nonnegative_cross_group_energy_lower {m d q f : Nat} (a : Fin q→Nat)
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : (i : Fin q)→Fin (a i+1)→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (r : CentroidBlock m→Fin (q+f))
    (am : ∀ i j,A i j∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (ra : ∀ i j,r (A i j)=Fin.castAdd f i) (rf : ∀ i,r (F i)=Fin.natAdd q i)
    (α : Nat→(i : Fin q)→Fin (a i+1)→R) (a0 : ∀ t i j,0≤α t i j)
    (a1 : ∀ t i,finSum (α t i)=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let Z := centroidCodeScaled X T
    let P : Nat→Fin (q+f)→Fin d→R := fun t=>Fin.addCases
      (fun i=>coordinates (fun j=>Z t (A i j)) (α t i)) (fun i=>Z t (F i))
    ∀ v : Fin (q+f)→Fin (q+f)→R,
    (∀ i j,i≠j→0≤v i j) →
    (∀ i j,i≠j→RealConverges (fun t=>dot (P t i) (P t j)) (v i j)) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((q+f:Nat):R))*(((q+f:Nat):R))-((q+f:Nat):R))-ε≤
      orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  intro Z P v vn scores
  have pick t (i : Fin (q+f)) (Y : Fin d→R) :
      ∃ B : CentroidBlock m,B∈centroidBlocks C ∧ r B=i ∧ dot (P t i) Y≤dot (Z t B) Y := by
    refine Fin.addCases (m:=q) (n:=f) (fun j=>?_) (fun j=>?_) i
    · obtain ⟨l,H⟩ := weighted_centroid_dot_has_anchor (fun k=>Z t (A j k)) Y (α t j)
        (by omega) (a0 t j) (a1 t j)
      exact ⟨A j l,am j l,ra j l,by simpa only [P,Fin.addCases_left] using H⟩
    · exact ⟨F j,fm j,rf j,by simp only [P,Fin.addCases_right];exact AwgnFieldToolkit.le_refl⟩
  have take t (e : Fin (q+f)×Fin (q+f)) :
      ∃ D E : CentroidBlock m,D∈centroidBlocks C ∧ E∈centroidBlocks C ∧ r D=e.1 ∧ r E=e.2 ∧
        dot (P t e.1) (P t e.2)≤dot (Z t D) (Z t E) := by
    obtain ⟨D,dm,dr,dP⟩ := pick t e.1 (P t e.2)
    obtain ⟨E,em,er,eP⟩ := pick t e.2 (Z t D)
    rw [dot_comm (P t e.2),dot_comm (Z t E)] at eP
    exact ⟨D,E,dm,em,dr,er,AwgnFieldToolkit.le_trans dP eP⟩
  let D := fun t e=>Classical.choose (take t e)
  let E := fun t e=>Classical.choose (Classical.choose_spec (take t e))
  have de t e : D t e∈centroidBlocks C ∧ E t e∈centroidBlocks C ∧ r (D t e)=e.1 ∧ r (E t e)=e.2 ∧
      dot (P t e.1) (P t e.2)≤dot (Z t (D t e)) (Z t (E t e)) :=
    Classical.choose_spec (Classical.choose_spec (take t e))
  let I := List.finRange (q+f)
  let edges := withinList I
  have nd : I.Nodup := List.nodup_finRange _
  have ne e (em : e∈edges) : e.1≠e.2 := (within_pair_mem I e em).2.2 nd
  have count : 2*edges.length+(q+f)=(q+f)*(q+f) := by simpa [I,edges] using within_list_count I
  have CR := congrArg (fun a:Nat=>(a:R)) count
  rw [natr_add,natr_mul,natr_mul] at CR
  exact weighted_edge_retraction_energy C full reg ho X hX T edges (fun t e=>(D t e,E t e)) r
    (within_oriented_unique I nd) ne (fun t e=>⟨(de t e).2.2.1,(de t e).2.2.2.1⟩)
    (fun t e _=>⟨(de t e).1,(de t e).2.1⟩) (by grind only)
    (fun t e=>dot (P t e.1) (P t e.2)) (fun e=>v e.1 e.2)
    (fun e h=>scores e.1 e.2 (ne e h))
    (PlanarAux.planar_fold_nonneg edges _ (fun e h=>vn e.1 e.2 (ne e h)))
    (fun t e _=>(de t e).2.2.2.2) φ φ0 φ1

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
