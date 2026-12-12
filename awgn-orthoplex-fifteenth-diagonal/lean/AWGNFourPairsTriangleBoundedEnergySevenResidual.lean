import AWGNMixedDependentFamilyEnergy
import AWGNTargetHeadTailReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum IndexedRank OriginData orthogBlocks)

theorem four_pairs_triangle_bounded_target_energySevenResidual {m d f : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin 4→Fin 2→CentroidBlock m) (B : Fin 3→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (am : ∀ i j,A i j∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (aa : ∀ i j,i≠j→∀ u v,A i u≠A j v) (ab : ∀ i j u,A i j≠B u)
    (fa : ∀ i j u,F i≠A j u) (fb : ∀ i j,F i≠B j) (fi : Function.Injective F)
    (α : Nat→Fin 4→Fin 2→R) (β : Nat→Fin 3→R)
    (α0 : ∀ t i j,0≤α t i j) (α1 : ∀ t i,finSum (α t i)=1)
    (β0 : ∀ t i,0≤β t i) (β1 : ∀ t,finSum (β t)=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let Z := centroidCodeScaled X T
    HasTargetDotEdges (5+f) (fun t=>Fin.addCases
      (Fin.cases (coordinates (fun j=>Z t (B j)) (β t)) (fun i=>coordinates (fun j=>Z t (A i j)) (α t i)))
      (fun i=>Z t (F i))) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((5+f:Nat):R))*(((5+f:Nat):R))-((5+f:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z edges
  have target := target_edges_first_group_then_tail _ _ _ edges
  have kEq : (4+f)+1=5+f := by omega
  rw [←kEq]
  apply mixed_first_dependent_simplex_family_energy (fun _ : Fin 4=>1) C full reg ho X hX T B A F bm am fm
    (fun i j l=>Ne.symm (ab j l i)) (fun i j=>Ne.symm (fb j i))
    (fun i j k=>Ne.symm (fa k i j)) aa fi β α β0 β1 α0 α1 φ φ0 φ1
  simpa only [←kEq] using target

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
