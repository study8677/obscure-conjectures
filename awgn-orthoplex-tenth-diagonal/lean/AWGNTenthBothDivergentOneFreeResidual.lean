import AWGNTenthTwoPairsThreeRegularBothDivergentResidual
import AWGNTenthBothDivergentCoveredTargets
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem actual_two_pairs_three_regular_reduce_one_free_guard {m n f : Nat}
    {V : Fin m→Fin (n+5)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+5)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (s : Nat→R) (K : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (sL : RealConverges s 0)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+5)→R)
    (Lab : TwoPairsThreeRegularLabels (centroidBlocks C) ω v)
    (F : Fin f→CentroidBlock m) (y : Fin f→Fin (n+5)→R)
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (fg : ∀ i,F i∈centroidBlocks C) (fi : Function.Injective F)
    (fa : ∀ i j k,F i≠Lab.A j k) (df : ∀ a i,Lab.D a≠F i)
    (P : TwoPairsThreeRegularDivergentPacket (centroidBlocks C) ω v Lab F y (centroidCodeScaled X T) s K)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    (∃ σ : Nat→Nat,StrictSteps σ ∧
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((2+f:Nat):R))*(((2+f:Nat):R))-((2+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)))
    ∨ (∀ r,(P.pk r).weight=0) ∧
      ∃ i j l : Fin 3,i≠j ∧ i≠l ∧ j≠l ∧
        0<P.b (Fin.castAdd f (0:Fin 2)) i ∧ 0<P.b (Fin.castAdd f (1:Fin 2)) j ∧
        (∀ k,k≠i→P.b (Fin.castAdd f (0:Fin 2)) k=0) ∧
        (∀ k,k≠j→P.b (Fin.castAdd f (1:Fin 2)) k=0) := by
  rcases actual_two_pairs_three_regular_reduce_both_divergent C full reg ho X hX T s K K0 sp sL ω v Lab F y
      mass fg fi fa df P φ φ0 φ1 with out|⟨r,rz,c,c0,eq,act,cZ,sep,pr,py,other⟩
  · exact Or.inl out
  have both q : (P.pk q).weight=0 := by
    rcases two_polar_label_covers r q with e|e
    · rwa [e]
    · rwa [e]
  have n01 : (0:Fin 2)≠1 := by decide
  obtain ⟨rep,pos,dis,yp⟩ := P.both_support_geometry sp both fg fa df
  rcases three_guard_disjoint_support_routes
    (P.b (Fin.castAdd f (0:Fin 2))) (P.b (Fin.castAdd f (1:Fin 2))) (P.b0 _) (P.b0 _)
    (pos 0) (pos 1) (dis 0 1 n01) with all|rem
  · exact Or.inl (actual_two_pairs_three_regular_both_divergent_full_cover_energy C full reg ho X hX T s K K0 sp sL
      ω v Lab F y mass fg fi fa df P both all φ φ0 φ1)
  · exact Or.inr ⟨both,rem⟩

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
