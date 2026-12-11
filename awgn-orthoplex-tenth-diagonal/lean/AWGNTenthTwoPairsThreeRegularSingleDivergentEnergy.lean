import AWGNTenthTwoPairsThreeRegularInitialReblend

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 4500000 in
theorem actual_two_pairs_three_regular_single_divergent_energy {m n f : Nat}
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
    (r : Fin 2) (wz : (P.pk r).weight=0) (other : 0<(P.pk (other_polar_label r)).weight)
    (c : Fin 3→R) (c0 : ∀ i,0≤c i) (act : ∃ i,0<c i) (ex : ∃ i,c i=0)
    (aRep : (P.pk r).val=(fun j=> -(coordinates (fun a=>v (Lab.D a)) c j)))
    (sep : ∀ a b,c a=0→0<c b→dot (v (Lab.D a)) (v (Lab.D b))=0)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((2+f:Nat):R))*(((2+f:Nat):R))-((2+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) := by
  let o' := other_polar_label r
  let VG := fun i=>v (Lab.D i)
  have run :
    ∃ σ,StrictSteps σ ∧ ∃ a : Nat,0<a ∧ ∃ M : Fin a→CentroidBlock m,
      (∀ i,M i∈centroidBlocks C) ∧ (∀ i j,Lab.A o' i≠M j) ∧ (∀ i j,F i≠M j) ∧
      ∃ θ : Nat→Fin a→R,(∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges (2+f) (fun t=>Fin.cases (coordinates (fun j=>centroidCodeScaled X T (σ t) (M j)) (θ t))
        (Fin.addCases (m:=1) (fun _=>coordinates (fun i=>centroidCodeScaled X T (σ t) (Lab.A o' i)) ((P.pk o').α (σ t)))
          (fun i=>centroidCodeScaled X T (σ t) (F i)))) := by
    obtain ⟨a,b,_,ap,_,pick,unused,pi,_,_,cp,z,cover,_,_,_,rep⟩ :=
      three_regular_polar_proper_support_census VG Lab.dd c c0 act ex sep
    have se j (free : ∀ i,pick i≠j) i : dot (v (Lab.D j)) (v (Lab.D (pick i)))=0 := by
      have z' : c j=0 := by
        rcases cover j with ⟨l,hl⟩|⟨l,hl⟩
        · exact False.elim (free l hl.symm)
        · rw [hl];exact z l
      exact sep j (pick i) z' (cp i)
    have xeq : (P.pk r).val=(fun j=> -(coordinates (fun i=>v (Lab.D (pick i))) (fun i=>c (pick i)) j)) := by
      have H : (P.pk r).val=(fun j=> -(coordinates VG c j)) := aRep
      rwa [rep] at H
    have H := P.finite_reblend_from_initial_subset (b:=a) K0 sp fg fi fa df r other sL mass wz pick (fun i j e=>pi i j e)
      ap se (fun i=>c (pick i)) cp xeq
    exact H
  obtain ⟨σ,ss,a,aP,M,mm,dm,dF,γ,γp,γm,edges⟩ := run
  cases a with
  | zero => simp at aP
  | succ a =>
   have sz : (1+f)+1=2+f := by omega
   have ed : HasTargetDotEdges ((1+f)+1) (fun t=>Fin.cases (coordinates (fun j=>centroidCodeScaled X T (σ t) (M j)) (γ t))
        (Fin.addCases (m:=1) (fun _=>coordinates (fun i=>centroidCodeScaled X T (σ t) (Lab.A o' i)) ((P.pk o').α (σ t)))
           (fun i=>centroidCodeScaled X T (σ t) (F i)))) := by simpa only [sz] using edges
   have lower := mixed_first_dependent_simplex_family_energy (fun _ : Fin 1=>1) C full reg ho
     (fun t=>X (σ t)) (fun i j=>limit_along_strict_steps _ _ (hX i j) σ ss) (fun t=>T (σ t))
     M (fun _=>Lab.A o') F mm (fun _=>Lab.am o') fg
     (fun i _ j=>Ne.symm (dm j i))
     (fun i j=>Ne.symm (dF j i))
     (fun _ j i=>Ne.symm (fa i o' j)) (fun i j no=>False.elim (no (Subsingleton.elim i j))) fi
     γ (fun t _=>(P.pk o').α (σ t)) (fun t i=>le_of_lt (γp t i)) γm
     (fun t _ j=>le_of_lt ((P.pk o').ap (σ t) j)) (fun t _=>(P.pk o').am (σ t)) φ φ0 φ1 ed
   exact ⟨σ,ss,by simpa only [sz] using lower⟩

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
