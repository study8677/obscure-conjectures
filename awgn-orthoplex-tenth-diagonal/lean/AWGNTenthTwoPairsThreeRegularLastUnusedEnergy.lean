import AWGNTenthTwoPairsThreeRegularLastUnusedClosed
import AWGNMixedDependentFamilyEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 13500000 in
theorem actual_two_pairs_three_regular_last_unused_energy {m n f : Nat}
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
    (pick : Fin 2→Fin 3) (pi : Function.Injective pick)
    (sepPick : ∀ j,(∀ i,pick i≠j)→∀ i,dot (v (Lab.D j)) (v (Lab.D (pick i)))=0)
    (coef : Fin 2→R) (act : ∀ a,0<coef a)
    (last : Fin 3) (absent : ∀ i,pick i≠last)
    (cover : ∀ j,j=last∨∃ i,pick i=j)
    (oldB : ∀ i,dot (v (Lab.D (pick i))) (P.pk (other_polar_label r)).val=0)
    (oldF : ∀ i j,dot (v (Lab.D (pick i))) (y j)=0)
    (aRep : (P.pk r).val=(fun j=> -(coordinates (fun a=>v (Lab.D (pick a))) coef j))) 
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((2+f:Nat):R))*(((2+f:Nat):R))-((2+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) := by
  obtain ⟨σ,ss,γ,γp,γm,edges⟩ := P.proper_last_unused_closed K0 sp sL mass fg fi fa df r wz other pick pi sepPick coef act last absent cover oldB oldF aRep
  let o' := other_polar_label r
  have ne : o'≠r := other_polar_label_ne _
  let A := pairRegularSites (Lab.A r) (fun j=>Lab.D (pick j))
  let M := appendReservedOwner A (Lab.D last)
  have ag i : A i∈centroidBlocks C := Fin.addCases (m:=2) (n:=2) (motive:=fun i=>A i∈centroidBlocks C)
    (fun i=>by simpa only [A,pairRegularSites,Fin.addCases_left] using Lab.am r i)
    (fun j=>by simpa only [A,pairRegularSites,Fin.addCases_right] using Lab.dm (pick j)) i
  have mm i : M i∈centroidBlocks C := Fin.addCases (m:=4) (n:=1) (motive:=fun i=>M i∈centroidBlocks C)
    (fun i=>by simpa only [M,append_reserved_owner_left] using ag i)
    (fun _=>by simpa only [M,append_reserved_owner_right] using Lab.dm last) i
  have md Y (ya : ∀ i,Y≠Lab.A r i) (yd : ∀ j,Y≠Lab.D j) i : Y≠M i := by
    refine Fin.addCases (m:=4) (n:=1) (motive:=fun i=>Y≠M i) ?_ ?_ i
    · intro j
      rw [show M (Fin.castAdd 1 j)=A j by simp only [M,append_reserved_owner_left]]
      exact Fin.addCases (m:=2) (n:=2) (motive:=fun j=>Y≠A j)
        (fun j=>by simpa only [A,pairRegularSites,Fin.addCases_left] using ya j)
        (fun j=>by simpa only [A,pairRegularSites,Fin.addCases_right] using yd (pick j)) j
    · intro j;simpa only [M,append_reserved_owner_right] using yd last
  have sz : (1+f)+1=2+f := by omega
  have ed : HasTargetDotEdges ((1+f)+1) (fun t=>Fin.cases (coordinates (fun i=>centroidCodeScaled X T (σ t) (M i)) (γ t))
        (Fin.addCases (m:=1) (fun _=>coordinates (fun j=>centroidCodeScaled X T (σ t) (Lab.A o' j)) ((P.pk o').α (σ t)))
          (fun i=>centroidCodeScaled X T (σ t) (F i)))) := by
    simpa only [sz,M,A,o'] using edges
  have lower := mixed_first_dependent_simplex_family_energy (fun _ : Fin 1=>1) C full reg ho
    (fun t=>X (σ t)) (fun i j=>limit_along_strict_steps _ _ (hX i j) σ ss) (fun t=>T (σ t))
    M (fun _=>Lab.A o') F mm (fun _=>Lab.am o') fg
    (fun i _ j=>Ne.symm (md _ (Lab.aa o' r ne j) (fun a=>Ne.symm (Lab.ad a o' j)) i))
    (fun i j=>Ne.symm (md _ (fa j r) (fun a=>Ne.symm (df a j)) i))
    (fun _ j i=>Ne.symm (fa i o' j)) (fun i j no=>False.elim (no (Subsingleton.elim i j))) fi
    γ (fun t _=>(P.pk o').α (σ t)) γp γm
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
