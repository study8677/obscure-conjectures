import AWGNTenthBothDivergentCoveredLane
import AWGNTwoHeterogeneousZeroTarget
import AWGNTwoHeterogeneousEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
theorem actual_two_pairs_three_regular_both_divergent_full_cover_energy {m n f : Nat}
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
    (both : ∀ r,(P.pk r).weight=0)
    (cover : ∀ i,0<P.b (Fin.castAdd f (0:Fin 2)) i ∨ 0<P.b (Fin.castAdd f (1:Fin 2)) i)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((2+f:Nat):R))*(((2+f:Nat):R))-((2+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) := by
  classical
  let base := centroidBlocks C
  let Z := centroidCodeScaled X T
  let c := fun r : Fin 2=>P.b (Fin.castAdd f r)
  let G := fun i=>v (Lab.D i)
  have n01 : (0:Fin 2)≠1 := by decide
  have n10 : (1:Fin 2)≠0 := Ne.symm n01
  obtain ⟨rep,cp,dis,yperp⟩ := P.both_support_geometry sp both fg fa df
  have yf i : y i=(fun _=>0) := by
    apply vanishes_if_spanning_polar_orthogonal G (P.b (Fin.natAdd 2 i)) (y i)
    · simpa only [G,Fin.addCases_right] using P.be (Fin.natAdd 2 i)
    · intro a
      rcases cover a with h|h
      · exact yperp 0 a i h
      · exact yperp 1 a i h
  have census r q (ne : r≠q) := three_regular_polar_proper_support_census G Lab.dd (c r)
    (P.b0 _) (cp r) (by obtain ⟨i,h⟩:=cp q; exact ⟨i,dis q r (Ne.symm ne) i h⟩) (P.sep _)
  obtain ⟨a,a',_,_,_,p,unused,pi,_,_,pp,pz,pu,_,_,_,pre⟩ := census 0 1 n01
  obtain ⟨b,b',_,_,_,q,waste,qi,_,_,qp,qz,qu,_,_,_,qre⟩ := census 1 0 n10
  have pcover i : (∃ j,p j=i) ∨ 0<c 1 i := by
    rcases cover i with h|h
    · left
      rcases pu i with ⟨j,e⟩|⟨j,e⟩
      · exact ⟨j,e.symm⟩
      · have H := pz j;rw [←e] at H;change 0<c 0 i at h;grind only
    · exact Or.inr h
  have qcover i : (∃ j,q j=i) ∨ 0<c 0 i := by
    rcases cover i with h|h
    · exact Or.inr h
    · left
      rcases qu i with ⟨j,e⟩|⟨j,e⟩
      · exact ⟨j,e.symm⟩
      · have H := qz j;rw [←e] at H;change 0<c 1 i at h;grind only
  have pRep : (P.pk 0).val=(fun j=> -(coordinates (fun i=>v (Lab.D (p i))) (fun i=>c 0 (p i)) j)) := by
    have E := rep 0
    change (P.pk 0).val=(fun j=> -(coordinates G (c 0) j)) at E
    rwa [pre] at E
  have qRep : (P.pk 1).val=(fun j=> -(coordinates (fun i=>v (Lab.D (q i))) (fun i=>c 1 (q i)) j)) := by
    have E := rep 1
    change (P.pk 1).val=(fun j=> -(coordinates G (c 1) j)) at E
    rwa [qre] at E
  obtain ⟨σ,ss,α,ap,am,⟨P1⟩⟩ := P.full_cover_one_lane K0 sp sL mass 0 1 n01 (both 0) (both 1)
    p (fun _ _ h=>pi _ _ h) (fun i=>c 0 (p i)) pp pRep (c 1) (P.b0 _) (rep 1) pcover
  let Pσ := P.along σ ss
  obtain ⟨τ,ts,β,bp,bm,⟨P2⟩⟩ := Pσ.full_cover_one_lane K0 (fun t=>sp (σ t)) (limit_along_strict_steps _ _ sL σ ss)
    mass 1 0 n10 (both 1) (both 0) q (fun _ _ h=>qi _ _ h) (fun i=>c 1 (q i)) qp qRep (c 0) (P.b0 _) (rep 0) qcover
  let ψ := fun t=>σ (τ t)
  have ps := strict_steps_compose_sequences σ τ ss ts
  let A := pairRegularSites (Lab.A 0) (fun i=>Lab.D (p i))
  let B := pairRegularSites (Lab.A 1) (fun i=>Lab.D (q i))
  have g {a : Nat} (r : Fin 2) (p : Fin a→Fin 3) (i : Fin (2+a)) :
      pairRegularSites (Lab.A r) (fun i=>Lab.D (p i)) i∈base := Fin.addCases (m:=2) (n:=a)
    (fun i=>by simpa only [pairRegularSites,Fin.addCases_left] using Lab.am r i)
    (fun i=>by simpa only [pairRegularSites,Fin.addCases_right] using Lab.dm (p i)) i
  have ext {a : Nat} (r : Fin 2) (p : Fin a→Fin 3) (S : CentroidBlock m)
      (sA : ∀ i,S≠Lab.A r i) (sD : ∀ i,S≠Lab.D (p i)) :
      ∀ i,S≠pairRegularSites (Lab.A r) (fun i=>Lab.D (p i)) i := Fin.addCases
        (motive:=fun i=>S≠pairRegularSites (Lab.A r) (fun i=>Lab.D (p i)) i)
        (fun i=>by simpa only [pairRegularSites,Fin.addCases_left] using sA i)
        (fun i=>by simpa only [pairRegularSites,Fin.addCases_right] using sD i)
  have ba : ∀ i j,B i≠A j := by
    refine Fin.addCases (motive:=fun i=>∀ j,B i≠A j) ?_ ?_
    · intro i
      simp only [B,pairRegularSites,Fin.addCases_left]
      exact ext 0 p _ (Lab.aa 1 0 n10 i) (fun j=>Ne.symm (Lab.ad (p j) 1 i))
    · intro i
      simp only [B,pairRegularSites,Fin.addCases_right]
      apply ext 0 p _ (Lab.ad (q i) 0)
      intro j e
      have ij := Lab.di e
      have H := dis 0 1 n01 (p j) (pp j)
      have Q := qp i
      change c 1 (p j)=0 at H
      rw [ij] at Q
      grind only
  have fA i : ∀ j,F i≠A j := ext 0 p _ (fa i 0) (fun j=>Ne.symm (df (p j) i))
  have fB i : ∀ j,F i≠B j := ext 1 q _ (fa i 1) (fun j=>Ne.symm (df (q j) i))
  have yz i j : RealConverges (fun t=>Z (ψ t) (F i) j) 0 := by
    simpa only [congrFun (yf i) j] using limit_along_strict_steps _ _ (P.yf i j) ψ ps
  have E := two_heterogeneous_zero_merges_target_edges (fun t=>P.W (ψ t)) (fun t=>Z (ψ t)) P.o
    (fun D=>D∈base) (fun t=>s (ψ t)) K P.Sa (fun t=>sp (ψ t)) A B (g 0 p) (g 1 q) ba
    (fun t=>α (τ t)) β (fun t i=>le_of_lt (ap (τ t) i)) (fun t i=>le_of_lt (bp t i)) (fun t=>am (τ t)) bm
    (P1.along τ ts) P2 F fg fA fB yz
  exact ⟨ψ,ps,two_heterogeneous_target_energy C full reg ho (fun t=>X (ψ t))
    (fun i j=>limit_along_strict_steps _ _ (hX i j) ψ ps) (fun t=>T (ψ t)) A B F (g 0 p) (g 1 q) fg
    ba fA fB fi (fun t=>α (τ t)) β (fun t i=>le_of_lt (ap (τ t) i)) (fun t i=>le_of_lt (bp t i))
    (fun t=>am (τ t)) bm φ φ0 φ1 E⟩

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
