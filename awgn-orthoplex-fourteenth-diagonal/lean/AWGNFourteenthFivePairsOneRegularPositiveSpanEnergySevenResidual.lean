import AWGNFourteenthFivePairSelectors
import AWGNTenthActualFourPairsEnergy
import AWGNPhysicalCenteredSimplexPacketSevenResidual
import AWGNFivePairsOneRegularPositiveSpanClosedSevenResidual
import AWGNMixedDependentFamilyEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 12000000 in
theorem actual_five_pairs_one_regular_multi_positive_or_opposedSevenResidual {m n f : Nat}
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
    (φ : R→R) (φ0 : ∀ x,0≤φ x) (φ1 : ∀ x,1+x≤φ x) :
    (∃ σ : Nat→Nat,StrictSteps σ ∧
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((4+f:Nat):R))*(((4+f:Nat):R))-((4+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (σ t)*T (σ t)) (X (σ t))) ∨
    (∃ r t : Fin 5,r≠t ∧ (P.pk r).weight=0 ∧ (P.pk t).weight=0 ∧
      let p := (P.pk r).val
      let q := (P.pk t).val
      let e := v D
      (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*q j=0) ∨
      (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*e j=0) ∨
      (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*q j+b*e j=0)) := by
  obtain ⟨r,t,rt,rz,tz,path⟩ := P.normal_routes ag dis fg fi fd az l lp lz D dg dz dp da df EI DE
  rcases path with op | op | op | ⟨c,d,cp,dpos,dep,polI,rest,fy⟩
  · exact Or.inr ⟨r,t,rt,rz,tz,Or.inl op⟩
  · exact Or.inr ⟨r,t,rt,rz,tz,Or.inr (Or.inl op)⟩
  · exact Or.inr ⟨r,t,rt,rz,tz,Or.inr (Or.inr op)⟩
  · let Z := centroidCodeScaled X T
    let pk := fun i=>simplex_covering_from_opposite_pair_sevenResidual (P.pk i) (P.c i) (P.op i)
    let pick : Fin 5→Sigma (fun _ : Fin 5=>Fin 2) := fun i=>⟨i,1⟩
    obtain ⟨_,_,_,_,_,basisOrth,_,_,_,_⟩ := simplex_family_compact_halfplane_geometry_sevenResidual (fun _ : Fin 5=>2)
      P.W P.W0 P.WL Z P.o (fun D=>D∈centroidBlocks C) A ag dis F fg fi fd s K P.H P.Q P.Sa P.Ga P.frame
      ω v az l lp lz pick EI D dg dz dp da df DE id (fun t=>Nat.lt_succ_self t) pk y P.yf P.iw P.iv
    have orthLim i : dot (v (A i 1)) (P.pk t).val=0 := by
      have H : dot (v (A i 1)) (pk t).val=0 := by
        simpa only [pick,Fin.addCases_left] using basisOrth i (Fin.castAdd f t)
      exact H
    let ix := spare_three_of_fiveSevenResidual r t
    have kr k : ix k≠r := (spare_three_of_five_validSevenResidual r t k rt).1
    have kt k : ix k≠t := (spare_three_of_five_validSevenResidual r t k rt).2
    have ixI : Function.Injective ix := fun i j e=>spare_three_of_five_injectiveSevenResidual r t i j rt e
    obtain ⟨σ,ss,γ,γp,γm,edges⟩ := P.positive_span_closed K0 sp ag ai dis fg fd az ep l lp lz D dg dz da df
      EI DE pairOr r t rt rz tz c d cp dpos dep polI orthLim rest fy
    let M := entryJoin3 (A r) (A t) (fun _ : Fin 1=>D)
    have rightM (q : Fin 1) : M (Fin.natAdd 4 q)=D :=
      entryJoin3_right (A r) (A t) (fun _ : Fin 1=>D) q
    have mm i : M i∈centroidBlocks C := by
      refine Fin.addCases (m:=4) (n:=1) (motive:=fun i=>M i∈centroidBlocks C) ?_ ?_ i
      · intro j
        refine Fin.addCases (m:=2) (n:=2) (motive:=fun j=>M (Fin.castAdd 1 j)∈centroidBlocks C) ?_ ?_ j
        · intro j;simpa only [M,entryJoin3_left] using ag r j
        · intro j;simpa only [M,entryJoin3_middle] using ag t j
      · intro j;rw [rightM];exact dg
    have dm E (ea : ∀ i,E≠A r i) (eb : ∀ i,E≠A t i) (ed : E≠D) i : E≠M i := by
      refine Fin.addCases (m:=4) (n:=1) (motive:=fun i=>E≠M i) ?_ ?_ i
      · intro j
        refine Fin.addCases (m:=2) (n:=2) (motive:=fun j=>E≠M (Fin.castAdd 1 j)) ?_ ?_ j
        · intro j;simpa only [M,entryJoin3_left] using ea j
        · intro j;simpa only [M,entryJoin3_middle] using eb j
      · intro j;rw [rightM];exact ed
    have lower := mixed_first_dependent_simplex_family_energy (fun _ : Fin 3=>1) C full reg ho
      (fun t=>X (σ t)) (fun i j=>limit_along_strict_steps _ _ (hX i j) σ ss) (fun t=>T (σ t))
      M (fun k=>A (ix k)) F mm (fun k=>ag (ix k)) fg
      (fun i k j=>Ne.symm (dm _ (dis _ _ (kr k) j) (dis _ _ (kt k) j) (Ne.symm (da (ix k) j)) i))
      (fun i j=>Ne.symm (dm _ (fd j r) (fd j t) (Ne.symm (df j)) i))
      (fun k j i=>Ne.symm (fd i (ix k) j)) (fun i j no=>dis _ _ (fun h=>no (ixI h))) fi
      γ (fun t k=>(P.pk (ix k)).α (σ t)) (fun t i=>le_of_lt (γp t i)) γm
      (fun t k j=>le_of_lt ((P.pk (ix k)).ap (σ t) j)) (fun t k=>(P.pk (ix k)).am (σ t)) φ φ0 φ1 edges
    have size : (3+f)+1=4+f := by omega
    exact Or.inl ⟨σ,ss,by simpa only [size] using lower⟩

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
