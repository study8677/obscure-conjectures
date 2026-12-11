import AWGNPairTriangleProperSupportTarget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks countSites)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 15500000 in
theorem PairTriangleTwoRegularDivergentPacket.full_target {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : PairTriangleTwoRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : PairTriangleTwoRegularDivergentPacket base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (mass : ∀ B∈base,ω B+coordSize (v B)=1)
    (fg : ∀ i,F i∈base) (fa : ∀ i j k,F i≠L.A j k) (df : ∀ a i,L.D a≠F i) :
    Nonempty (TwoMacroTargetWitness base Z F) := by
  obtain ⟨r,rz,c,c0,rep,act,sep,bPerp,fPerp⟩ := P.route
  let q := other_polar_label r
  have nq : q≠r := other_polar_label_ne r
  have rq : r≠q := Ne.symm nq
  by_cases qp : 0<(P.pk q).weight
  · by_cases all : ∀ i,0<c i
    · exact P.full_support_single_target K0 sp mass r q rq rz qp c all rep (fun a=>bPerp a (all a) q rq)
        (fun a=>fPerp a (all a)) fg fa df
    · obtain ⟨i,ip⟩ := act
      have cz : c (other_polar_label i)=0 := by
        have H := c0 (other_polar_label i)
        by_cases p : 0<c (other_polar_label i)
        · exfalso
          apply all
          intro a
          rcases two_polar_label_covers i a with h|h
          · rwa [h]
          · rwa [h]
        · grind only
      have ep : ∀ j,(P.pk r).val j= -(c i*v (L.D i) j) := by
        rw [two_polar_coordinates_singleton _ c i cz] at rep
        exact congrFun rep
      exact P.proper_support_single_target K0 sp mass r q i rq rz qp (c i) ip ep
        (sep _ _ cz ip) (bPerp i ip q rq) (fPerp i ip) fg fa df
  · have qz : (P.pk q).weight=0 := by have H := (P.pk q).weight0;grind only
    have both i : (P.pk i).weight=0 := by
      rcases two_polar_label_covers r i with h|h
      · rwa [h]
      · rwa [h]
    exact P.both_divergent_target K0 sp mass both fg fa df

set_option maxHeartbeats 20000000 in
theorem tenth_actual_pair_triangle_two_regular_closed {m n f : Nat}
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
    (Lab : PairTriangleTwoRegularLabels (centroidBlocks C) ω val)
    (F : Fin f→CentroidBlock m) (fm : ∀ i,F i∈centroidBlocks C) (fi : Function.Injective F)
    (fd : ∀ i j a,F i≠Lab.A j a) (df : ∀ a i,Lab.D a≠F i) (y : Fin f→Fin (n+5)→R)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (y i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((2+f:Nat):R))*(((2+f:Nat):R))-((2+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) := by
  obtain ⟨ρ,rs,route⟩ := tenth_actual_pair_triangle_two_regular_begin C hfull reg ho X hX T rank K hk0 ht hT cap
    w ω val w0 wl vl mass Lab F fm fi fd df y hvF φ φ0 φ1
  rcases route with direct|packet
  · exact ⟨ρ,rs,direct⟩
  · obtain ⟨P⟩ := packet
    have sp t : 0<(1:R)/T (ρ t) := inverse_positive_of_positive _ (ht (ρ t))
    obtain ⟨M⟩ := P.full_target hk0 sp mass fm fd df
    have E := TwoMacroTargetWitness.tangent_energy C hfull reg ho (fun t=>X (ρ t))
      (fun i j=>limit_along_strict_steps _ _ (hX i j) ρ rs) (fun t=>T (ρ t)) F fm fi M φ φ0 φ1
    obtain ⟨σ,ss,L⟩ := E
    exact ⟨(fun t=>ρ (σ t)),strict_steps_compose_sequences ρ σ rs ss,L⟩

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
