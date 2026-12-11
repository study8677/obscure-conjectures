import AWGNTargetHeadTailReindex
import AWGNDependentFamilySubtargetEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)
open AwgnBisection (StrictSteps)

structure ThreeGroupSizedSubtargetWitness {m d f : Nat} (good : CentroidBlock m→Prop)
    (Z : Nat→CentroidBlock m→Fin d→R) (F : Fin f→CentroidBlock m) (k : Nat) where
  σ : Nat→Nat
  ss : StrictSteps σ
  arity : Fin 3→Nat
  A : (i : Fin 3)→Fin (arity i+1)→CentroidBlock m
  ag : ∀ i j,good (A i j)
  aa : ∀ i j,i≠j→∀ u w,A i u≠A j w
  af : ∀ i j k,A i j≠F k
  α : Nat→(i : Fin 3)→Fin (arity i+1)→R
  ap : ∀ t i j,0≤α t i j
  am : ∀ t i,finSum (α t i)=1
  edges : HasTargetDotEdges k (fun t=>Fin.addCases
    (fun i=>coordinates (fun j=>Z (σ t) (A i j)) (α t i)) (fun i=>Z (σ t) (F i)))

theorem ThreeGroupSizedSubtargetWitness.energy {m d f k : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    {F : Fin f→CentroidBlock m} (fm : ∀ i,F i∈centroidBlocks C) (fi : Function.Injective F)
    (P : ThreeGroupSizedSubtargetWitness (fun D=>D∈centroidBlocks C) (centroidCodeScaled X T) F k)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T (P.σ t)*T (P.σ t)) (X (P.σ t)) := by
  have E := dependent_family_subtarget_energy P.arity (by omega) C full reg ho
    (fun t=>X (P.σ t)) (fun i j=>limit_along_strict_steps _ _ (hX i j) P.σ P.ss) (fun t=>T (P.σ t))
    P.A F P.ag fm P.af P.aa fi P.α P.ap P.am φ φ0 φ1 P.edges
  exact E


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
