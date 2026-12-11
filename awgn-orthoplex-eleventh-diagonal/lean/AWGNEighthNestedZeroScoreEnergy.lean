import AWGNEighthPairSingletonRouteEnergy
import AWGNEighthExteriorFiveSites

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)

set_option maxHeartbeats 2800000 in
theorem eighth_nested_five_zero_score_energy {m d k : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (am : ∀ i,A i∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C) (dm : D∈centroidBlocks C)
    (fm : ∀ i,F i∈centroidBlocks C)
    (r : CentroidBlock m→Fin (k+2)) (ra : ∀ i,r (A i)=0) (rd : r D=0)
    (rb : ∀ i,r (B i)=(0:Fin (k+1)).succ) (rf : ∀ i,r (F i)=i.succ.succ)
    (θ : Nat→Fin 5→R) (θ0 : ∀ t i,0≤θ t i) (mass : ∀ t,finSum (θ t)=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let Z := centroidCodeScaled X T
    let S := exteriorSites A B D
    let U := fun t=>coordinates (fun i=>Z t (S i)) (θ t)
    (∀ i, RealConverges (fun t=>dot (U t) (Z t (F i))) 0) →
    (∀ i j,RealConverges (fun t=>Z t (F i) j) 0) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((k+1:Nat):R))*(((k+1:Nat):R))-((k+1:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z S U UZ fZ
  let fold : Fin (k+2)→Fin (k+1) := Fin.cases 0 (Fin.cases 0 Fin.succ)
  let rt := fun x=>fold (r x)
  have rA i : rt (A i)=0 := by unfold rt;rw [ra];rfl
  have rB i : rt (B i)=0 := by unfold rt;rw [rb];rfl
  have rD : rt D=0 := by unfold rt;rw [rd];rfl
  have rF i : rt (F i)=i.succ := by unfold rt;rw [rf];rfl
  have mem : ∀ i,S i∈centroidBlocks C := by
    refine exterior_sites_cases (fun i=>S i∈centroidBlocks C) (fun i=>?_) (fun i=>?_) ?_
    · simpa only [S,exteriorSites_A] using am i
    · simpa only [S,exteriorSites_B] using bm i
    · simpa only [S,exteriorSites_D] using dm
  have rS : ∀ i,rt (S i)=0 := by
    refine exterior_sites_cases (fun i=>rt (S i)=0) (fun i=>?_) (fun i=>?_) ?_
    · simpa only [S,exteriorSites_A] using rA i
    · simpa only [S,exteriorSites_B] using rB i
    · simpa only [S,exteriorSites_D] using rD
  let M : Nat→Fin (k+1)→Fin d→R := fun t=>Fin.cases (U t) (fun i=>Z t (F i))
  have Ed : ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) 0 := by
    intro i j
    refine Fin.cases (fun j=>?_) (fun i j=>?_) i j
    · exact Fin.cases (fun h=>False.elim (h rfl)) (fun j _=>UZ j) j
    · refine Fin.cases (fun _=>?_) (fun j _=>?_) j
      · simpa only [M,Fin.cases_succ,Fin.cases_zero,AwgnFieldProjection.dot_comm (Z _ (F i))] using UZ i
      · have H := limit_dot _ _ _ _ (fZ i) (fZ j)
        simpa only [M,Fin.cases_succ,AwgnFieldProjection.dot_zero_right] using H
  have E : HasTargetDotEdges (k+1) M := by
    have H := target_dot_edges_of_compression M (fun _ (_ : Fin 0)=>0)
      (fun _=>0) Ed (fun i j _=>by
        rw [show (fun _ : Fin 0=>(0:R))=(fun _=>0) by rfl,AwgnFieldProjection.dot_zero_right]
        exact AwgnFieldToolkit.le_refl)
    simpa only [Nat.sub_zero] using H
  exact target_macro_limit_edges_energy C hfull reg ho X hX T S F mem fm rt rS rF θ θ0 mass φ φ0 φ1 E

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
