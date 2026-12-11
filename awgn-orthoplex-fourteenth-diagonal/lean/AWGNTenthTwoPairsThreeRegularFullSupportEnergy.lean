import AWGNTenthTwoPairsThreeRegularFullSupport
import AWGNMixedDependentFamilyEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 13500000 in
theorem actual_two_pairs_three_regular_full_support_energy {m n f : Nat}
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
    (r : Fin 2) (wz : (P.pk r).weight=0) (c : Fin 3→R) (act : ∀ i,0<c i)
    (aRep : (P.pk r).val=(fun j=> -(coordinates (fun a=>v (Lab.D a)) c j)))
    (perp : ∀ i,i≠r→∀ a,dot (v (Lab.D a)) (P.pk i).val=0)
    (perpF : ∀ i a,dot (v (Lab.D a)) (y i)=0)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((2+f:Nat):R))*(((2+f:Nat):R))-((2+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) := by
  obtain ⟨σ,ss,γ,γp,γm,edges⟩ := P.full_support_closed K0 sp sL mass fg fa df r wz c act aRep perp perpF
  let o' := other_polar_label r
  have ne : o'≠r := other_polar_label_ne _
  let M := pairRegularSites (Lab.A r) Lab.D
  have mm i : M i∈centroidBlocks C := Fin.addCases (m:=2) (n:=3) (motive:=fun i=>M i∈centroidBlocks C)
    (fun i=>by simpa only [M,pairRegularSites,Fin.addCases_left] using Lab.am r i)
    (fun j=>by simpa only [M,pairRegularSites,Fin.addCases_right] using Lab.dm j) i
  have md Y (ya : ∀ i,Y≠Lab.A r i) (yd : ∀ j,Y≠Lab.D j) i : Y≠M i :=
    Fin.addCases (m:=2) (n:=3) (motive:=fun i=>Y≠M i)
      (fun i=>by simpa only [M,pairRegularSites,Fin.addCases_left] using ya i)
      (fun j=>by simpa only [M,pairRegularSites,Fin.addCases_right] using yd j) i
  have lower := mixed_first_dependent_simplex_family_energy (fun _ : Fin 1=>1) C full reg ho
    (fun t=>X (σ t)) (fun i j=>limit_along_strict_steps _ _ (hX i j) σ ss) (fun t=>T (σ t))
    M (fun _=>Lab.A o') F mm (fun _=>Lab.am o') fg
    (fun i _ j=>Ne.symm (md _ (Lab.aa o' r ne j) (fun a=>Ne.symm (Lab.ad a o' j)) i))
    (fun i j=>Ne.symm (md _ (fa j r) (fun a=>Ne.symm (df a j)) i))
    (fun _ j i=>Ne.symm (fa i o' j)) (fun i j no=>False.elim (no (Subsingleton.elim i j))) fi
    γ (fun t _=>(P.pk o').α (σ t)) γp γm
    (fun t _ j=>le_of_lt ((P.pk o').ap (σ t) j)) (fun t _=>(P.pk o').am (σ t)) φ φ0 φ1 edges
  have sz : (1+f)+1=2+f := by omega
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
