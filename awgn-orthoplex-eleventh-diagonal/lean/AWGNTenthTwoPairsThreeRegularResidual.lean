import AWGNTenthTwoPairsThreeRegularAtLeastTwoEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 13500000 in
theorem actual_two_pairs_three_regular_reduce_proper_routes {m n f : Nat}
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
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t))) ∨
    ∃ r : Fin 2,(P.pk r).weight=0 ∧ ∃ c : Fin 3→R,(∀ a,0≤c a) ∧
      (P.pk r).val=(fun j=> -(coordinates (fun a=>v (Lab.D a)) c j)) ∧
      (∃ a,0<c a) ∧ (∃ a,c a=0) ∧
      (∀ a b,c a=0→0<c b→dot (v (Lab.D a)) (v (Lab.D b))=0) ∧
      (∀ j,j≠r→∀ a,0<c a→dot (v (Lab.D a)) (P.pk j).val=0) ∧
      (∀ j a,0<c a→dot (v (Lab.D a)) (y j)=0) ∧
      ((P.pk (other_polar_label r)).weight=0 ∨ ∀ a b,0<c a→0<c b→a=b) := by
  obtain ⟨r,rz,c,c0,eq,act,sep,perp,perpF⟩ := P.route
  by_cases all : ∀ a,0<c a
  · exact Or.inl (actual_two_pairs_three_regular_full_support_energy C full reg ho X hX T s K K0 sp sL
      ω v Lab F y mass fg fi fa df P r rz c all eq (fun i ne a=>perp a (all a) i (Ne.symm ne))
      (fun i a=>perpF a (all a) i) φ φ0 φ1)
  have Z : ∃ a,c a=0 := by
    by_cases ex : ∃ a,c a=0
    · exact ex
    · exfalso
      apply all
      intro a
      have p := c0 a
      have n : c a≠0 := fun h=>ex ⟨a,h⟩
      grind only
  by_cases other : 0<(P.pk (other_polar_label r)).weight
  · by_cases two : ∃ a b,a≠b ∧ 0<c a ∧ 0<c b
    · exact Or.inl (actual_two_pairs_three_regular_at_least_two_active_energy C full reg ho X hX T s K K0 sp sL
        ω v Lab F y mass fg fi fa df P r rz other c c0 two eq sep
        (fun i ne a hp=>perp a hp i (Ne.symm ne)) (fun i a hp=>perpF a hp i) φ φ0 φ1)
    · exact Or.inr ⟨r,rz,c,c0,eq,act,Z,sep,(fun i ne a hp=>perp a hp i (Ne.symm ne)),
        (fun i a hp=>perpF a hp i),Or.inr (fun a b ap bp=>Classical.byContradiction (fun ne=>two ⟨a,b,ne,ap,bp⟩))⟩
  · have W := (P.pk (other_polar_label r)).weight0
    exact Or.inr ⟨r,rz,c,c0,eq,act,Z,sep,(fun i ne a hp=>perp a hp i (Ne.symm ne)),
      (fun i a hp=>perpF a hp i),Or.inl (by grind only)⟩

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
