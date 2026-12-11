import AWGNTenthThreePairsOneRegularPositiveSpanEnergy
import AWGNTenthThreePairsOneRegularAllDivergentEnergy
import AWGNMixedDependentFamilyEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 12000000 in
theorem actual_three_pairs_one_regular_reduce_exactly_two_opposed {m n f : Nat}
    {V : Fin m→Fin (n+5)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+5)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (s : Nat→R) (K : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+5)→R)
    (A : Fin 3→Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (F : Fin f→CentroidBlock m) (y : Fin f→Fin (n+5)→R)
    (ag : ∀ i j,A i j∈centroidBlocks C) (ai : ∀ i,Function.Injective (A i))
    (dg : D∈centroidBlocks C) (da : ∀ i j,D≠A i j)
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (fg : ∀ i,F i∈centroidBlocks C) (fi : Function.Injective F)
    (fd : ∀ i j k,F i≠A j k) (df : ∀ i,D≠F i)
    (az : ∀ i j,ω (A i j)=0) (dz : ω D=0)
    (ep : ∀ i,0<dot (v (A i 0)) (v (A i 0))) (dp : 0<dot (v D) (v D))
    (l : Fin 3→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (DE0 : ∀ i,dot (v (A i 0)) (v D)=0)
    (EI : CoordinateIndependent (fun i=>v (A i 1))) (DE : ∀ i,dot (v (A i 1)) (v D)=0)
    (pairOr : ∀ i j,i≠j→dot (v (A i 1)) (v (A j 1))=0)
    (P : ThreePairsOneRegularMultiMacroPacket (centroidBlocks C) ω v A F y (centroidCodeScaled X T) s K)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    (∃ σ : Nat→Nat,StrictSteps σ ∧
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((2+f:Nat):R))*(((2+f:Nat):R))-((2+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t))) ∨
    (∃ r t k : Fin 3,r≠t ∧ k≠r ∧ k≠t ∧ (P.pk r).weight=0 ∧ (P.pk t).weight=0 ∧ 0<(P.pk k).weight ∧
      let p := (P.pk r).val
      let q := (P.pk t).val
      let e := v D
      (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*q j=0) ∨
      (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*e j=0) ∨
      (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*q j+b*e j=0)) := by
  classical
  by_cases all : ∀ i,(P.pk i).weight=0
  · exact Or.inl (actual_three_pairs_one_regular_all_divergent_energy C full reg ho X hX T s K K0 sp
      ω v A D F y ag ai dg da dis fg fi fd df az dz ep dp l lp lz DE0 EI DE pairOr P all φ φ0 φ1)
  · rcases actual_three_pairs_one_regular_multi_positive_or_opposed C full reg ho X hX T s K K0 sp
      ω v A D F y ag ai dg da dis fg fi fd df az dz ep dp l lp lz EI DE pairOr P φ φ0 φ1 with done | ⟨r,t,rt,rz,tz,path⟩
    · exact Or.inl done
    · obtain ⟨k,kr,kt⟩ := third_fin_three_exists r t rt
      have wz : (P.pk k).weight≠0 := by
        intro z
        apply all
        intro i
        rcases three_distinct_fin_three_cover r t k i rt kr kt with h|h|h
        · rwa [h]
        · rwa [h]
        · rwa [h]
      have wPos : 0<(P.pk k).weight := by
        have w0 := (P.pk k).weight0
        grind only
      exact Or.inr ⟨r,t,k,rt,kr,kt,rz,tz,wPos,path⟩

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
