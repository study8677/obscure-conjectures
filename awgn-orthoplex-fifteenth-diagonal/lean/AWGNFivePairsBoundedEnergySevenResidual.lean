import AWGNMixedDependentFamilyEnergy
import AWGNTargetHeadTailReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum IndexedRank OriginData orthogBlocks)

set_option maxHeartbeats 5200000 in
theorem five_pairs_bounded_target_energySevenResidual {m d f : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A : Fin 5→Fin 2→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (am : ∀ i j,A i j∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (aa : ∀ i j,i≠j→∀ u v,A i u≠A j v)
    (fa : ∀ i j u,F i≠A j u) (fi : Function.Injective F)
    (α : Nat→Fin 5→Fin 2→R)
    (α0 : ∀ t i j,0≤α t i j) (α1 : ∀ t i,finSum (α t i)=1)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    let Z := centroidCodeScaled X T
    HasTargetDotEdges (5+f) (fun t=>Fin.addCases
      (fun i=>coordinates (fun j=>Z t (A i j)) (α t i))
      (fun i=>Z t (F i))) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((5+f:Nat):R))*(((5+f:Nat):R))-((5+f:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro Z edges
  have form t i : coordinates (fun j=>Z t (A i j)) (α t i)=
      Fin.cases (coordinates (fun j=>Z t (A 0 j)) (α t 0))
        (fun i : Fin 4=>coordinates (fun j=>Z t (A i.succ j)) (α t i.succ)) i := by
    refine Fin.cases ?_ ?_ i <;> intros <;> rfl
  have target := target_edges_first_group_then_tail
    (fun t=>coordinates (fun j=>Z t (A 0 j)) (α t 0))
    (fun t (i : Fin 4)=>coordinates (fun j=>Z t (A i.succ j)) (α t i.succ))
    (fun t (i : Fin f)=>Z t (F i))
    (by simpa only [←form] using edges)
  have kEq : (4+f)+1=5+f := by omega
  rw [←kEq]
  apply mixed_first_dependent_simplex_family_energy (fun _ : Fin 4=>1) C full reg ho X hX T (A 0)
    (fun i : Fin 4=>A i.succ) F (am 0) (fun i=>am i.succ) fm
      (fun j i l=>aa 0 i.succ (Ne.symm (Fin.succ_ne_zero i)) j l)
      (fun i j=>Ne.symm (fa j 0 i)) (fun i u j=>Ne.symm (fa j i.succ u))
      (fun i j h=>aa i.succ j.succ (fun e=>h (Fin.succ_inj.mp e))) fi
      (fun t=>α t 0) (fun t i=>α t i.succ)
      (fun t=>α0 t 0) (fun t=>α1 t 0) (fun t i=>α0 t i.succ) (fun t i=>α1 t i.succ) φ φ0 φ1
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
