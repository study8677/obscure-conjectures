import AWGNEighthNestedZeroScoreEnergy
import AWGNEighthPairSingletonPostdualComplete
import AWGNEighthPairSingletonPostdualRoute
import AWGNEighthPairSingletonRouteEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 6600000 in
theorem eighth_actual_two_pairs_exterior_lower_closed {m n k : Nat}
    {V : Fin m→Fin (n+4)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+4)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (Bd : ∀ i j,B i≠A j) (Fd : ∀ i j,F i≠A j) (FB : ∀ i j,F i≠B j)
    (dA : ∀ j,D≠A j) (dB : ∀ j,D≠B j) (dF : ∀ i,F i≠D)
    (Fi : ∀ i j,F i=F j→i=j)
    (am : ∀ i,A i∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C) (fm : ∀ i,F i∈centroidBlocks C)
    (dm : D∈centroidBlocks C) (inj : ∀ i j,exteriorSites A B D i=exteriorSites A B D j→i=j)
    (r : CentroidBlock m→Fin (k+2)) (ra : ∀ i,r (A i)=0)
    (rb : ∀ i,r (B i)=(0:Fin (k+1)).succ) (rd : r D=0) (rf : ∀ i,r (F i)=i.succ.succ)
    (rank : countSites C.singularTails=n)
    (K : R) (hk0 : 0≤K) (ht : ∀ t,0<T t) (hT : DivergesPositively T)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R)
    (val : CentroidBlock m→Fin (n+4)→R) (f : Fin k→Fin (n+4)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*centroidCodeScaled X T t D j) (val D j))
    (mass : ∀ D∈centroidBlocks C,ω D+coordSize (val D)=1)
    (dz : ω D=0) (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0) (fp : ∀ i,0<ω (F i))
    (oppA : dot (val (A 1)) (val (A 0))<0) (oppB : dot (val (B 1)) (val (B 0))<0)
    (cA cB : R) (ca : 0<cA) (cb : 0<cB)
    (relA : ∀ j,val (A 1) j= -(cA*val (A 0) j)) (relB : ∀ j,val (B 1) j= -(cB*val (B 0) j))
    (AB : dot (val (A 0)) (val (B 0))=0)
    (covers : ∀ E∈centroidBlocks C,(∀ i,E≠exteriorSites A B D i)→∃ i,E=F i)
    (hvF : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (F i) j) (f i j))
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat, StrictSteps σ ∧
      (∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((k+1:Nat):R))*(((k+1:Nat):R))-((k+1:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t))) := by
  classical
  obtain ⟨σ,σs,route⟩ := eighth_actual_two_pairs_exterior_reduce_covering_after_dual_close C hfull reg ho X hX T
    A B D F Bd Fd FB dA dB dF Fi am bm fm dm inj r ra rb rd rf rank K hk0 ht hT cap w ω val f
    w0 wl vl mass dz az bz fp oppA oppB cA cB ca cb relA relB AB covers hvF φ φ0 φ1
  rcases route with E|⟨o,pack⟩
  · exact ⟨σ,σs,E⟩
  let z := fun t=>centroidCodeScaled X T (σ t)
  let s := fun t=>(1:R)/T (σ t)
  have gl i : exteriorSites A B D i∈centroidBlocks C := by
    refine exterior_sites_cases (fun i=>exteriorSites A B D i∈centroidBlocks C) ?_ ?_ ?_ i
    · intro i;simpa only [exteriorSites_A] using am i
    · intro i;simpa only [exteriorSites_B] using bm i
    · simpa only [exteriorSites_D] using dm
  have fd i j : F i≠exteriorSites A B D j := by
    refine exterior_sites_cases (fun j=>F i≠exteriorSites A B D j) ?_ ?_ ?_ j
    · intro j;simpa only [exteriorSites_A] using Fd i j
    · intro j;simpa only [exteriorSites_B] using FB i j
    · simpa only [exteriorSites_D] using dF i
  have dp : 0<dot (val D) (val D) := by
    apply centroid_heavy_self_positive
    have H:=mass D dm
    rwa [dz,AwgnFieldToolkit.zero_add] at H
  have routes := eighth_covering_postdual_has_closed_singleton_route z (fun E=>E∈centroidBlocks C)
    A B D F val f o s K hk0 pack (fun {i j} e=>inj i j e) gl fd fm
    (fun i j=>limit_along_strict_steps _ _ (hvF i j) σ σs) covers cA cB ca cb relA relB AB dp
  let flip : Fin (k+2)→Fin (k+2) := Fin.cases (0:Fin (k+1)).succ
    (Fin.cases 0 (fun i=>i.succ.succ))
  let r' := fun E=>if E=D then 0 else flip (r E)
  have rA i : r' (A i)=(0:Fin (k+1)).succ := by
    simp only [r',ite_eq_right (Ne.symm (dA i)),ra]
    rfl
  have rB i : r' (B i)=0 := by
    simp only [r',ite_eq_right (Ne.symm (dB i)),rb]
    rfl
  have rD : r' D=0 := by simp only [r',ite_true]
  have rF i : r' (F i)=i.succ.succ := by
    simp only [r',ite_eq_right (dF i),rf]
    rfl
  rcases routes with H|H
  · obtain ⟨τ,τs,Θ,β,μ,t0,b0,m0,tm,bm',H⟩ := H
    let ψ := fun t=>σ (τ t)
    have ψs : StrictSteps ψ := fun t=>Nat.lt_of_lt_of_le (σs (τ t))
      (AwgnBisection.strict_steps_mono σ σs _ _ (τs t))
    rcases H with H|H
    · refine ⟨ψ,ψs,?_⟩
      exact eighth_pair_singleton_route_energy C hfull reg ho (fun t=>X (ψ t))
        (fun i j=>limit_along_strict_steps _ _ (hX i j) ψ ψs) (fun t=>T (ψ t))
        A B D F am bm dm fm r ra rd rb rf Θ β μ t0 b0 m0 tm bm' φ φ0 φ1 H
    · obtain ⟨J,θ,tp,tm,fz,score⟩ := H
      let χ := fun t=>ψ (t+J)
      have χs : StrictSteps χ := fun t=>by
        change ψ (t+J)<ψ ((t+1)+J)
        rw [show (t+1)+J=t+J+1 by omega]
        exact ψs (t+J)
      refine ⟨χ,χs,?_⟩
      exact eighth_nested_five_zero_score_energy C hfull reg ho (fun t=>X (χ t))
        (fun i j=>limit_along_strict_steps _ _ (hX i j) χ χs) (fun t=>T (χ t))
        A B D F am bm dm fm r ra rd rb rf θ (fun t i=>le_of_lt (tp t i)) tm φ φ0 φ1 score
        (fun i j=>by
          change RealConverges (fun t=>centroidCodeScaled X T (χ t) (F i) j) 0
          simpa only [fz i j] using limit_along_strict_steps _ _ (hvF i j) χ χs)
  · obtain ⟨τ,τs,Θ,β,μ,t0,b0,m0,tm,bm',H⟩ := H
    let ψ := fun t=>σ (τ t)
    have ψs : StrictSteps ψ := fun t=>Nat.lt_of_lt_of_le (σs (τ t))
      (AwgnBisection.strict_steps_mono σ σs _ _ (τs t))
    rcases H with H|H
    · refine ⟨ψ,ψs,?_⟩
      exact eighth_pair_singleton_route_energy C hfull reg ho (fun t=>X (ψ t))
        (fun i j=>limit_along_strict_steps _ _ (hX i j) ψ ψs) (fun t=>T (ψ t))
        B A D F bm am dm fm r' rB rD rA rF Θ β μ t0 b0 m0 tm bm' φ φ0 φ1 H
    · obtain ⟨J,θ,tp,tm,fz,score⟩ := H
      let χ := fun t=>ψ (t+J)
      have χs : StrictSteps χ := fun t=>by
        change ψ (t+J)<ψ ((t+1)+J)
        rw [show (t+1)+J=t+J+1 by omega]
        exact ψs (t+J)
      refine ⟨χ,χs,?_⟩
      exact eighth_nested_five_zero_score_energy C hfull reg ho (fun t=>X (χ t))
        (fun i j=>limit_along_strict_steps _ _ (hX i j) χ χs) (fun t=>T (χ t))
        B A D F bm am dm fm r' rB rD rA rF θ (fun t i=>le_of_lt (tp t i)) tm φ φ0 φ1 score
        (fun i j=>by
          change RealConverges (fun t=>centroidCodeScaled X T (χ t) (F i) j) 0
          simpa only [fz i j] using limit_along_strict_steps _ _ (hvF i j) χ χs)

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
