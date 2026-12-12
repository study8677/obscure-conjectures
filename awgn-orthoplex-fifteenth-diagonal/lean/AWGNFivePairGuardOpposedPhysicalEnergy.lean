import AWGNFourteenthFivePairSelectors
import AWGNFourteenthActualFivePairsOneRegularBeginSevenResidual
import AWGNFivePairsGuardOpposedAllTerminal
import AWGNOpposedHistoricalSponsorsNoReturn
import AWGNSimplexFamilyCompactPolarGeometrySevenResidual
import AWGNMixedDependentFamilySubtargetEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent OriginData IndexedRank orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 23000000 in
theorem FivePairsOneRegularMultiMacroPacketSevenResidual.guard_opposed_physical_energy {m n f : Nat}
    {V : Fin m→Fin (n+7)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+7)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (s : Nat→R) (K : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (A : Fin 5→Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (F : Fin f→CentroidBlock m) (y : Fin f→Fin (n+7)→R)
    (P : FivePairsOneRegularMultiMacroPacketSevenResidual (centroidBlocks C) ω v A F y (centroidCodeScaled X T) s K)
    (ag : ∀ i j,A i j∈centroidBlocks C) (ai : ∀ i,Function.Injective (A i))
    (dg : D∈centroidBlocks C) (da : ∀ i j,D≠A i j) (dd : ∀ i j,i≠j→∀ u w,A i u≠A j w)
    (fg : ∀ i,F i∈centroidBlocks C) (fi : Function.Injective F)
    (fa : ∀ i j k,F i≠A j k) (df : ∀ i,D≠F i)
    (az : ∀ i j,ω (A i j)=0) (dz : ω D=0)
    (ep : ∀ i,0<dot (v (A i 0)) (v (A i 0))) (dp : 0<dot (v D) (v D))
    (ei : CoordinateIndependent (fun i=>v (A i 1)))
    (de : ∀ i j,dot (v (A i j)) (v D)=0)
    (ao : ∀ i j,i≠j→dot (v (A i 1)) (v (A j 1))=0)
    (l : Fin 5→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (r : Fin 5) (rz : (P.pk r).weight=0) (c : R) (cp : 0<c)
    (rep : (P.pk r).val=(fun j=> -(c*v D j)))
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    ∃ τ : Nat→Nat,StrictSteps τ ∧ ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((4+f:Nat):R))*(((4+f:Nat):R))-((4+f:Nat):R))-ε≤
        orderedTangentEnergy φ (T (τ t)*T (τ t)) (X (τ t)) := by
  let Z := centroidCodeScaled X T
  let good := fun D=>D∈centroidBlocks C
  let pk := fun i=>simplex_covering_from_opposite_pair_sevenResidual (P.pk i) (P.c i) (P.op i)
  let pick : Fin 5→Sigma (fun _ : Fin 5=>Fin (1+1)) := fun i=>⟨i,1⟩
  obtain ⟨xW,xE,xD,yD,score⟩ := simplex_family_compact_polar_geometry_seven (fun _ : Fin 5=>1+1)
    P.W P.W0 P.WL Z P.o good A ag dd F fg fi fa s K P.H P.Q P.Sa P.Ga P.frame ω v az l lp lz
    pick D dg dz da df id (fun t=>Nat.lt_succ_self t) pk y P.yf P.iw P.iv
  let old := HistoricalGuardSponsor.ofCover (pk r) (ag r) sp (v D) c cp rz rep
  have bd i (ne : i≠r) : dot (v D) (P.pk i).val=0 :=
    simplex_covering_no_return_from_historical_sponsor (pk i) (v D) sp old
      (fun j k=>dd r i (Ne.symm ne) j k)
      (by simpa only [Fin.addCases_left] using xD (Fin.castAdd f i))
  have yd i : dot (v D) (y i)=0 :=
    finite_exterior_no_return_from_historical_sponsor old (F i) (fg i) (fa i r) (y i) (P.yf i)
      (by simpa only [Fin.addCases_right] using xD (Fin.natAdd 5 i))
  rcases five_pairs_guard_opposed_all_terminal_seven P.W P.W0 P.WL Z P.o good s K P.H P.Q P.Sa P.Ga K0 sp P.frame
    A D ag ai dg da dd v ω az dz P.pk P.c P.cp P.op ep dp (fun i=>de i 0)
    (fun i=>v (A i 1)) (fun _=>rfl) ei (fun i=>de i 1) ao l lp lz F fg fi fa df y P.yf r rz c cp
    (fun j=>congrFun rep j)
    (fun i _ j=>by simpa only [pick,pk,simplex_covering_from_opposite_pair_sevenResidual,Fin.addCases_left] using xE j (Fin.castAdd f i)) bd
    (fun i j=>by simpa only [pick,Fin.addCases_right] using xE j (Fin.natAdd 5 i)) yd
    P.iw P.iv with ⟨τ,ts,γ,γp,γm,ed⟩|⟨⟨Tgt⟩⟩
  · let ix := spare_four_of_fiveSevenResidual r
    let M := appendReservedOwner (A r) D
    have ri i : ix i≠r := spare_four_of_five_avoidsSevenResidual r i
    have ii : Function.Injective ix := fun i j e=>spare_four_of_five_injectiveSevenResidual r i j e
    have mg i : good (M i) := Fin.addCases (motive:=fun i=>good (M i))
      (fun i=>by simpa only [M,append_reserved_owner_left] using ag r i)
      (fun _=>by simpa only [M,append_reserved_owner_right] using dg) i
    have ma i j k : M i≠A (ix j) k := Fin.addCases (motive:=fun i=>M i≠A (ix j) k)
      (fun i=>by simpa only [M,append_reserved_owner_left] using dd r _ (Ne.symm (ri j)) i k)
      (fun _=>by simpa only [M,append_reserved_owner_right] using da (ix j) k) i
    have mf i j : M i≠F j := Fin.addCases (motive:=fun i=>M i≠F j)
      (fun i=>by simpa only [M,append_reserved_owner_left] using Ne.symm (fa j r i))
      (fun _=>by simpa only [M,append_reserved_owner_right] using df j) i
    exact ⟨τ,ts,mixed_first_dependent_simplex_subtarget_energy (fun _ : Fin 4=>1) C full reg ho (fun t=>X (τ t))
      (fun i j=>limit_along_strict_steps _ _ (hX i j) τ ts) (fun t=>T (τ t)) M (fun i=>A (ix i)) F mg
      (fun i=>ag (ix i)) fg ma mf (fun i j k=>Ne.symm (fa k (ix i) j))
      (fun i j ne=>dd (ix i) (ix j) (fun e=>ne (ii e))) fi γ (fun t i=>(P.pk (ix i)).α (τ t)) γp γm
      (fun t i j=>le_of_lt ((P.pk (ix i)).ap _ _)) (fun t i=>(P.pk (ix i)).am _) φ φ0 φ1 ed⟩
  · refine ⟨Tgt.σ,Tgt.ss,?_⟩
    have E := Tgt.energy C full reg ho X hX T fg fi (by omega) φ φ0 φ1
    exact E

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
