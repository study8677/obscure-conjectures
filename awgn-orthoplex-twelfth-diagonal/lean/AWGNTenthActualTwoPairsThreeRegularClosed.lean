import AWGNTenthBothDivergentOneFreeResidual
import AWGNTenthOneFreeBothLanes
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks countSites)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem actual_two_pairs_three_regular_packet_energy {m n f : Nat}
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
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((2+f:Nat):R))*(((2+f:Nat):R))-((2+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) := by
  rcases actual_two_pairs_three_regular_reduce_one_free_guard C full reg ho X hX T s K K0 sp sL ω v Lab F y
    mass fg fi fa df P φ φ0 φ1 with E|⟨both,i,j,l,ij,il,jl,ip,jp,iz,jz⟩
  · exact E
  · obtain ⟨M⟩ := P.one_free_both_lanes_target K0 sp sL mass fg fa df both i j l ij il jl ip jp iz jz
    exact TwoMacroTargetWitness.tangent_energy C full reg ho X hX T F fg fi M φ φ0 φ1

set_option maxHeartbeats 14000000 in
theorem tenth_actual_two_pairs_three_regular_closed {m n f : Nat}
    {V : Fin m→Fin (n+5)→R} {L : List (AwgnFieldProjection.VectorBlock R (n+5))} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+5)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (val : CentroidBlock m→Fin (n+5)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (Lab : TwoPairsThreeRegularLabels (centroidBlocks C) ω val)
    (F : Fin f→CentroidBlock m) (fm : ∀ i,F i∈centroidBlocks C) (fi : Function.Injective F)
    (fd : ∀ i j a,F i≠Lab.A j a) (df : ∀ a i,Lab.D a≠F i) (y : Fin f→Fin (n+5)→R)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (y i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((2+f:Nat):R))*(((2+f:Nat):R))-((2+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) := by
  obtain ⟨ρ,rs,route⟩ := tenth_actual_two_pairs_three_regular_begin C hfull reg ho X hX T rank K hk0 ht hT cap
    w ω val w0 wl vl mass Lab F fm fi fd df y hvF φ φ0 φ1
  rcases route with direct|pack
  · exact ⟨ρ,rs,direct⟩
  · obtain ⟨P⟩ := pack
    let s := fun t=>(1:R)/T (ρ t)
    have sp t : 0<s t := inverse_positive_of_positive _ (ht (ρ t))
    have tl : DivergesPositively (fun t=>T (ρ t)) := by
      intro a
      obtain ⟨N,hn⟩ := hT a
      exact ⟨N,fun t h=>hn _ (Nat.le_trans h (AwgnBisection.strict_steps_ge_id ρ rs t))⟩
    have sL : RealConverges s 0 := reciprocal_diverges_to_zero (fun t=>T (ρ t)) (fun t=>ht (ρ t)) tl
    obtain ⟨σ,ss,E⟩ := actual_two_pairs_three_regular_packet_energy C hfull reg ho
      (fun t=>X (ρ t)) (fun i j=>limit_along_strict_steps _ _ (hX i j) ρ rs) (fun t=>T (ρ t))
      s K hk0 sp sL ω val Lab F y mass fm fi fd df P φ φ0 φ1
    exact ⟨(fun t=>ρ (σ t)),strict_steps_compose_sequences ρ σ rs ss,E⟩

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
