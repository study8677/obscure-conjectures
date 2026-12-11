import AWGNTenthThreePairsOneRegularOnlyOpposedWithSingleton
import AWGNTenthThreePairsOneRegularMacroSingletonEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 12000000 in
theorem actual_three_pairs_one_regular_all_routes {m n f : Nat}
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
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((2+f:Nat):R))*(((2+f:Nat):R))-((2+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) := by
  rcases actual_three_pairs_one_regular_reduce_opposed_with_singleton C full reg ho X hX T s K K0 sp
    ω v A D F y ag ai dg da dis fg fi fd df az dz ep dp l lp lz DE0 EI DE pairOr P φ φ0 φ1 with
    H|⟨r,t,k,rt,kr,kt,rz,tz,kp,ar|ar₂⟩
  · exact H
  · obtain ⟨a,b,ap,bp,eq⟩ := ar
    have anti : OpposedNormalRays (v D) (P.pk r).val := by
      have an : a≠0 := by grind only
      have rp : 0<b/a := (dual_positive_quantities_nonzero _ _ bp ap).2.2.2
      refine ⟨b/a,rp,fun j=>?_⟩
      have D1 := AwgnFieldToolkit.div_mul_cancel (a:=b) an
      have D2 := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) an
      have H := eq j
      have E := congrArg (fun x:R=>x*(1/a)) H
      grind only
    exact actual_three_pairs_one_regular_macro_singleton_opposed_energy C full reg ho X hX T s K K0 sp
      ω v A D F y ag ai dg da dis fg fi fd df az dz ep dp l lp lz EI DE DE0 pairOr P r t k rt kr kt rz tz kp anti φ φ0 φ1
  · obtain ⟨a,b,ap,bp,eq⟩ := ar₂
    have anti : OpposedNormalRays (v D) (P.pk t).val := by
      have an : a≠0 := by grind only
      have rp : 0<b/a := (dual_positive_quantities_nonzero _ _ bp ap).2.2.2
      refine ⟨b/a,rp,fun j=>?_⟩
      have D1 := AwgnFieldToolkit.div_mul_cancel (a:=b) an
      have D2 := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) an
      have H := eq j
      have E := congrArg (fun x:R=>x*(1/a)) H
      grind only
    exact actual_three_pairs_one_regular_macro_singleton_opposed_energy C full reg ho X hX T s K K0 sp
      ω v A D F y ag ai dg da dis fg fi fd df az dz ep dp l lp lz EI DE DE0 pairOr P t r k (Ne.symm rt) kt kr tz rz kp anti φ φ0 φ1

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
