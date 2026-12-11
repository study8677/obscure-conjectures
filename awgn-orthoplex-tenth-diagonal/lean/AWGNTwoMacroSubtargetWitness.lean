import AWGNTwoPositiveWidthSubtargetEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

structure TwoMacroSubtargetWitness {m d f : Nat} (base : List (CentroidBlock m))
    (Z : Nat→CentroidBlock m→Fin d→R) (F : Fin f→CentroidBlock m) (k : Nat) where
  ρ : Nat→Nat
  rs : StrictSteps ρ
  a : Nat
  b : Nat
  A : Fin a→CentroidBlock m
  B : Fin b→CentroidBlock m
  apos : 0<a
  bpos : 0<b
  ag : ∀ i,A i∈base
  bg : ∀ i,B i∈base
  ba : ∀ i j,B i≠A j
  fa : ∀ i j,F i≠A j
  fb : ∀ i j,F i≠B j
  α : Nat→Fin a→R
  β : Nat→Fin b→R
  ap : ∀ t i,0≤α t i
  bp : ∀ t i,0≤β t i
  am : ∀ t,finSum (α t)=1
  bm : ∀ t,finSum (β t)=1
  edges : HasTargetDotEdges k (fun t=>Fin.addCases (m:=2)
    (Fin.cases (coordinates (fun i=>Z (ρ t) (A i)) (α t))
      (fun _ : Fin 1=>coordinates (fun i=>Z (ρ t) (B i)) (β t))) (fun i=>Z (ρ t) (F i)))

def TwoMacroSubtargetWitness.unbase {m d f k : Nat} {base : List (CentroidBlock m)}
    {Z : Nat→CentroidBlock m→Fin d→R} {F : Fin f→CentroidBlock m}
    (σ : Nat→Nat) (ss : StrictSteps σ) (W : TwoMacroSubtargetWitness base (fun t=>Z (σ t)) F k) :
    TwoMacroSubtargetWitness base Z F k :=
  ⟨(fun t=>σ (W.ρ t)),strict_steps_compose_sequences σ W.ρ ss W.rs,W.a,W.b,W.A,W.B,W.apos,W.bpos,
    W.ag,W.bg,W.ba,W.fa,W.fb,W.α,W.β,W.ap,W.bp,W.am,W.bm,W.edges⟩

set_option maxHeartbeats 6500000 in
theorem TwoMacroSubtargetWitness.tangent_energy {m d f k : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈centroidBlocks C) (fi : Function.Injective F)
    (P : TwoMacroSubtargetWitness (centroidBlocks C) (centroidCodeScaled X T) F k)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((k:Nat):R))*(((k:Nat):R))-((k:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) := by
  obtain ⟨ρ,rs,a,b,A,B,ap,bp,ag,bg,ba,fa,fb,α,β,a0,b0,am,bm,E⟩ := P
  cases a with
  | zero => exact False.elim (Nat.not_lt_zero _ ap)
  | succ a =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero _ bp)
    | succ b =>
      exact ⟨ρ,rs,two_positive_width_subtarget_energy C full reg ho (fun t=>X (ρ t))
        (fun i j=>limit_along_strict_steps _ _ (hX i j) ρ rs) (fun t=>T (ρ t)) A B F ag bg fg
        ba fa fb fi α β a0 b0 am bm φ φ0 φ1 E⟩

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
