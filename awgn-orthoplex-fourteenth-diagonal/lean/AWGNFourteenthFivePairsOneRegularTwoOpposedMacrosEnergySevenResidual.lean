import AWGNFourteenthFivePairSelectors
import AWGNTenthActualFourPairsEnergy
import AWGNPhysicalCenteredSimplexPacketSevenResidual
import AWGNFivePairsOneRegularOpposedMacrosClosedSevenResidual
import AWGNMixedDependentFamilyEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 12000000 in
theorem actual_five_pairs_one_regular_two_opposed_macs_energySevenResidual {m n f : Nat}
    {V : Fin m→Fin (n+7)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+7)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (s : Nat→R) (K : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (A : Fin 5→Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (F : Fin f→CentroidBlock m) (y : Fin f→Fin (n+7)→R)
    (ag : ∀ i j,A i j∈centroidBlocks C) (ai : ∀ i,Function.Injective (A i))
    (dg : D∈centroidBlocks C) (da : ∀ i j,D≠A i j)
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (fg : ∀ i,F i∈centroidBlocks C) (fi : Function.Injective F)
    (fd : ∀ i j k,F i≠A j k) (df : ∀ i,D≠F i)
    (az : ∀ i j,ω (A i j)=0) (dz : ω D=0)
    (ep : ∀ i,0<dot (v (A i 0)) (v (A i 0))) (dp : 0<dot (v D) (v D))
    (l : Fin 5→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (EI : CoordinateIndependent (fun i=>v (A i 1))) (DE : ∀ i,dot (v (A i 1)) (v D)=0)
    (pairOr : ∀ i j,i≠j→dot (v (A i 1)) (v (A j 1))=0)
    (P : FivePairsOneRegularMultiMacroPacketSevenResidual (centroidBlocks C) ω v A F y (centroidCodeScaled X T) s K)
    (r t : Fin 5) (rt : r≠t)
    (rz : (P.pk r).weight=0) (tz : (P.pk t).weight=0) (kp : ∀ k,k≠r→k≠t→0<(P.pk k).weight)
    (ab : OpposedNormalRays (P.pk t).val (P.pk r).val)
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((4+f:Nat):R))*(((4+f:Nat):R))-((4+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t)) := by
    let ix := spare_three_of_fiveSevenResidual r t
    have kr k : ix k≠r := (spare_three_of_five_validSevenResidual r t k rt).1
    have kt k : ix k≠t := (spare_three_of_five_validSevenResidual r t k rt).2
    have ixI : Function.Injective ix := fun i j h=>spare_three_of_five_injectiveSevenResidual r t i j rt h
    obtain ⟨σ,ss,γ,γ0,γm,edges⟩ := P.two_opposed_macs_closed K0 sp ag ai dis fi fg fd az ep l lp lz
      D dg dz dp da df EI DE pairOr r t rt rz tz kp ab
    let U : Fin 4→CentroidBlock m := Fin.addCases (m:=2) (n:=2) (motive:=fun _=>CentroidBlock m) (A r) (A t)
    let M := appendReservedOwner U D
    have leftM (q : Fin 2) : M (Fin.castAdd 1 (Fin.castAdd 2 q))=A r q := by
      simp only [M,U,append_reserved_owner_left,Fin.addCases_left]
    have middleM (q : Fin 2) : M (Fin.castAdd 1 (Fin.natAdd 2 q))=A t q := by
      simp only [M,U,append_reserved_owner_left,Fin.addCases_right]
    have rightM (q : Fin 1) : M (Fin.natAdd 4 q)=D :=
      append_reserved_owner_right _ _ q
    have mm i : M i∈centroidBlocks C := by
      refine Fin.addCases (m:=4) (n:=1) (motive:=fun i=>M i∈centroidBlocks C) ?_ ?_ i
      · intro j
        refine Fin.addCases (m:=2) (n:=2) (motive:=fun j=>M (Fin.castAdd 1 j)∈centroidBlocks C) ?_ ?_ j
        · intro j;simpa only [leftM] using ag r j
        · intro j;simpa only [middleM] using ag t j
      · intro j;rw [rightM];exact dg
    have dm E (ea : ∀ i,E≠A r i) (eb : ∀ i,E≠A t i) (ed : E≠D) i : E≠M i := by
      refine Fin.addCases (m:=4) (n:=1) (motive:=fun i=>E≠M i) ?_ ?_ i
      · intro j
        refine Fin.addCases (m:=2) (n:=2) (motive:=fun j=>E≠M (Fin.castAdd 1 j)) ?_ ?_ j
        · intro j;simpa only [leftM] using ea j
        · intro j;simpa only [middleM] using eb j
      · intro j;rw [rightM];exact ed
    have size : (3+f)+1=4+f := by omega
    have ed : HasTargetDotEdges ((3+f)+1) (fun t=>Fin.cases
        (coordinates (fun i=>centroidCodeScaled X T (σ t) (M i)) (γ t))
        (Fin.addCases (m:=3) (fun i=>coordinates (fun j=>centroidCodeScaled X T (σ t) (A (ix i) j)) ((P.pk (ix i)).α (σ t)))
          (fun i=>centroidCodeScaled X T (σ t) (F i)))) := by
      simpa only [size,M,U] using edges
    have lower := mixed_first_dependent_simplex_family_energy (fun _ : Fin 3=>1) C full reg ho
      (fun t=>X (σ t)) (fun i j=>limit_along_strict_steps _ _ (hX i j) σ ss) (fun t=>T (σ t))
      M (fun i=>A (ix i)) F mm (fun i=>ag (ix i)) fg
      (fun i k j=>Ne.symm (dm _ (dis _ _ (kr k) j) (dis _ _ (kt k) j) (Ne.symm (da (ix k) j)) i))
      (fun i j=>Ne.symm (dm _ (fd j r) (fd j t) (Ne.symm (df j)) i))
      (fun k j i=>Ne.symm (fd i (ix k) j)) (fun i j no=>dis _ _ (fun h=>no (ixI h))) fi
      γ (fun t i=>(P.pk (ix i)).α (σ t)) γ0 γm
      (fun t i j=>le_of_lt ((P.pk (ix i)).ap (σ t) j)) (fun t i=>(P.pk (ix i)).am (σ t)) φ φ0 φ1 ed
    exact ⟨σ,ss,by simpa only [size] using lower⟩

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
