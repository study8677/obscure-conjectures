import AWGNOneMacroAfterBlendTargetsSevenResidual
import AWGNFiniteGuardSupportPartition
import AWGNCompactPreparedMergeWithoutOpponent
import AWGNSimplexRegularFirstHistoryFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent joinVectors)
open AwgnBisection (StrictSteps)

structure OneMacroHistoryStateSevenResidual {m n f : Nat}
    (base : List (CentroidBlock m)) (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m)
    (s : Nat→R) (K H Q S G : R)
    (fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (F : Fin f→CentroidBlock m) (y : Fin f→Fin (n+7)→R) (d b : Nat) where
  a : Nat
  e : Nat
  size : e+d+b=7
  A : Fin a→CentroidBlock m
  E : Fin e→Fin (n+7)→R
  D : Fin b→CentroidBlock m
  ap : 0<a
  ag : ∀ i,A i∈base
  ai : Function.Injective A
  fa : ∀ i j,F i≠A j
  dg : ∀ i,D i∈base
  di : Function.Injective D
  da : ∀ i j,D i≠A j
  df : ∀ i j,D i≠F j
  dz : ∀ i,ω (D i)=0
  ei : CoordinateIndependent E
  ew : ∀ i j,dot (W0 i) (E j)=0
  ed : ∀ i j,dot (E i) (v (D j))=0
  ey : ∀ i j,dot (E i) (y j)=0
  vi : CoordinateIndependent (fun i=>v (D i))
  off : ∀ i j,i≠j→dot (v (D i)) (v (D j))≤0
  stage : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E

structure OneMacroTargetWitnessSevenResidual {m n f : Nat}
    (base : List (CentroidBlock m)) (Z : Nat→CentroidBlock m→Fin (n+7)→R)
    (F : Fin f→CentroidBlock m) (k : Nat) where
  σ : Nat→Nat
  ss : StrictSteps σ
  a : Nat
  A : Fin a→CentroidBlock m
  apos : 0<a
  ag : ∀ i,A i∈base
  fa : ∀ i j,F i≠A j
  θ : Nat→Fin a→R
  tp : ∀ t i,0≤θ t i
  tm : ∀ t,finSum (θ t)=1
  score : HasTargetDotEdges k (fun t=>Fin.cases
    (coordinates (fun i=>Z (σ t) (A i)) (θ t)) (fun i=>Z (σ t) (F i)))

def OneMacroTerminalSevenResidual {m n f : Nat} (base : List (CentroidBlock m))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (F : Fin f→CentroidBlock m) (k : Nat) : Prop :=
  Nonempty (OneMacroTargetWitnessSevenResidual base Z F k) ∨
  ∃ σ : Nat→Nat,StrictSteps σ ∧ HasTargetDotEdges k (fun t i=>Z (σ t) (F i))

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
