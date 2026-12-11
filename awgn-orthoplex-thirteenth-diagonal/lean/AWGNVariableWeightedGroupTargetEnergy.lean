import AWGNWeightedMacroEnergy
import AWGNEighthTwoPlaneSelector

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 5200000 in
theorem variable_weighted_groups_target_energy {m d n k : Nat} (a : Fin n→Nat)
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : (i : Fin n)→Fin (a i+1)→CentroidBlock m)
    (r : CentroidBlock m→Fin n)
    (am : ∀ i j,A i j∈centroidBlocks C)
    (ra : ∀ i j,r (A i j)=i)
    (α : Nat→(i : Fin n)→Fin (a i+1)→R) (a0 : ∀ t i j,0≤α t i j)
    (a1 : ∀ t i,finSum (α t i)=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let Z := centroidCodeScaled X T
    let P := fun t i=>coordinates (fun j=>Z t (A i j)) (α t i)
    HasTargetDotEdges k P →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  intro Z P target
  obtain ⟨edges,ct,Ndup,Nne,lim,ls,ms⟩ := target
  have pick t (i : Fin n) (Y : Fin d→R) :
      ∃ B : CentroidBlock m,B∈centroidBlocks C ∧ r B=i ∧ dot (P t i) Y≤dot (Z t B) Y := by
    obtain ⟨j,H⟩ := weighted_centroid_dot_has_anchor (fun k=>Z t (A i k)) Y (α t i)
        (by omega) (a0 t i) (a1 t i)
    exact ⟨A i j,am i j,ra i j,H⟩
  have take t (e : Fin n×Fin n) :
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
  have cardAux (k l : Nat) (ct : k*(k-1)≤2*l) : 4*((k:R)*(k:R)-(k:R))≤8*(l:R) := by
    cases k with
    | zero =>
      have H := nat_real_nonnegative l
      change (4:R)*(0*0-0)≤8*(l:R)
      have J := AwgnFieldToolkit.mul_nonneg (show (0:R)≤8 by grind) H
      grind only
    | succ k =>
      have J := nat_real_le ct
      rw [Nat.add_sub_cancel] at J
      rw [natr_mul,natr_mul,natr_add] at J
      have E' : ((k+1:Nat):R)=((k:Nat):R)+1 := by exact natr_add k 1
      rw [E']
      have J' := AwgnFieldToolkit.mul_le_mul_of_nonneg_left J (show (0:R)≤4 by grind)
      grind only
  exact weighted_edge_retraction_energy C full reg ho X hX T edges (fun t e=>(D t e,E t e)) r
    Ndup Nne (fun t e=>⟨(de t e).2.2.1,(de t e).2.2.2.1⟩)
    (fun t e _=>⟨(de t e).1,(de t e).2.1⟩) (cardAux _ _ ct)
    (fun t e=>dot (P t e.1) (P t e.2)) lim ls ms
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
