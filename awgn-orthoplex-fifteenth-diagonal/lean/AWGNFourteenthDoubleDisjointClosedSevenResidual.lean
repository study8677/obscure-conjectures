import AWGNFourteenthFivePairSelectors
import AWGNTenthActualFourPairsEnergy
import AWGNZeroMergedFamiliesTargetFive
import AWGNFourteenthFullSupportClosedSevenResidual
import AWGNPairSingletonOpposedGuardTwoDependenciesSevenResidual
import AWGNZeroMergedFamiliesTargetSevenResidual
import AWGNSimplexCoveringPairAdapterSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

def five_double_regular_group_pred : Fin 5→Nat := Fin.cases 2 (Fin.cases 2 (fun _ : Fin 3=>1))

def five_double_regular_group_arity (i : Fin 5) : Nat := five_double_regular_group_pred i+1

def five_double_regular_groups {m : Nat} (A B : Fin 3→CentroidBlock m) (C : Fin 3→Fin 2→CentroidBlock m) :
    (i : Fin 5)→Fin (five_double_regular_group_arity i)→CentroidBlock m :=
  Fin.cases (motive:=fun i=>Fin (five_double_regular_group_arity i)→CentroidBlock m) A
    (Fin.cases (motive:=fun i=>Fin (five_double_regular_group_arity i.succ)→CentroidBlock m) B C)

def five_double_regular_weights (α β : Fin 3→R) (γ : Fin 3→Fin 2→R) :
    (i : Fin 5)→Fin (five_double_regular_group_arity i)→R :=
  Fin.cases (motive:=fun i=>Fin (five_double_regular_group_arity i)→R) α
    (Fin.cases (motive:=fun i=>Fin (five_double_regular_group_arity i.succ)→R) β γ)

set_option maxHeartbeats 19000000 in
theorem FivePairsTwoRegularDivergentPacketSevenResidual.double_disjoint_closed {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {L : FivePairsTwoRegularLabelsSevenResidual base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FivePairsTwoRegularDivergentPacketSevenResidual base ω v L F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (mass : ∀ B∈base,ω B+coordSize (v B)=1)
    (fg : ∀ i,F i∈base) (fa : ∀ i j k,F i≠L.A j k) (df : ∀ a i,L.D a≠F i)
    (r r' : Fin 5) (rr : r≠r')
    (a : Fin 2) (b c : R) (bp : 0<b) (cp : 0<c)
    (wz : (P.pk r).weight=0) (wz' : (P.pk r').weight=0)
    (pv : ∀ j,(P.pk r).val j= -(b*v (L.D a) j))
    (qv : ∀ j,(P.pk r').val j= -(c*v (L.D (other_polar_label a)) j))
    (cross : dot (v (L.D 0)) (v (L.D 1))=0)
    (kw : ∀ k,k≠r→k≠r'→0<(P.pk k).weight)
    (kv : ∀ k,k≠r→k≠r'→∀ j,(P.pk k).val j=0) (fy : ∀ i j,y i j=0) :
    let ix := spare_three_of_fiveSevenResidual r r'
    let A := five_double_regular_groups (appendReservedOwner (L.A r) (L.D a))
        (appendReservedOwner (L.A r') (L.D (other_polar_label a))) (fun j=>L.A (ix j))
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ α β : Nat→Fin 3→R,
      (∀ t i,0<α t i) ∧ (∀ t,finSum (α t)=1) ∧ (∀ t i,0<β t i) ∧ (∀ t,finSum (β t)=1) ∧
      HasTargetDotEdges (5+f) (fun t=>Fin.addCases
        (fun i=>coordinates (fun j=>Z (σ t) (A i j))
          (five_double_regular_weights (α t) (β t) (fun j=>(P.pk (ix j)).α (σ t)) i))
        (fun i=>Z (σ t) (F i))) := by
  classical
  intro ix A
  let d := other_polar_label a
  let X := L.A r
  let Y := L.A r'
  let C := fun j=>L.A (ix j)
  have kr j : ix j≠r := (spare_three_of_five_validSevenResidual r r' j rr).1
  have kr' j : ix j≠r' := (spare_three_of_five_validSevenResidual r r' j rr).2
  have ixI : Function.Injective ix := fun a b h=>spare_three_of_five_injectiveSevenResidual r r' a b rr h
  let D := L.D a
  let E := L.D d
  have de : D≠E := fun h=>other_polar_label_ne a (L.di h).symm
  have ov : dot (v D) (v E)=0 := by
    refine Fin.cases (motive:=fun a=>dot (v (L.D a)) (v (L.D (other_polar_label a)))=0) ?_ ?_ a
    · have H : other_polar_label 0=(1:Fin 2) := by decide
      rwa [H]
    · intro i
      obtain rfl : i=0 := Subsingleton.elim _ _
      have H : (0:Fin 1).succ=(1:Fin 2) := Fin.ext rfl
      rw [H,show other_polar_label (1:Fin 2)=0 by decide,dot_comm]
      exact cross
  have pA i : 0<dot (v (L.A i 0)) (v (L.A i 0)) := by
    apply centroid_heavy_self_positive
    have H := mass _ (L.am i 0)
    rwa [L.az,AwgnFieldToolkit.zero_add] at H
  have GL := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
  have norm D (dg : D∈base) i : dot (P.W0 i) (v D)=0 :=
    GL.2.1 D dg _ _ (fun t=>le_of_lt (compact_weight_positive _ _))
      (fun t=>compact_weight_profile_mass _ _) (P.iv D dg) i
  have kills x (xW : ∀ i,dot (P.W0 i) x=0) (u : dot (v (X 0)) x=0) (v' : dot (v (Y 0)) x=0)
      (c : ∀ j,dot (v (C j 0)) x=0) (d0 : dot (v D) x=0) (e0 : dot (v E) x=0) : x=(fun _=>0) := by
    apply five_pair_two_polar_full_spanSevenResidual P.W0 (fun i=>v (L.A i 0)) (fun i=>v (L.D i)) GL.1 L.ee L.dd
      (fun i j=>norm _ (L.am j 0) i) (fun i j=>norm _ (L.dm j) i) L.eo x xW ?_ ?_
    · intro i
      rcases spare_three_of_five_coversSevenResidual r r' i rr with h|h|⟨j,h⟩
      · rw [h];exact u
      · rw [h];exact v'
      · rw [h];exact c j
    · intro i
      rcases two_polar_label_covers a i with h|h
      · rw [h];exact d0
      · rw [h];exact e0
  let pbS := simplex_covering_from_opposite_pair_sevenResidual (P.pk r') (P.c r') (P.op r')
  obtain ⟨σ,ss,α,αp,αm,G1⟩ := fixed_pair_singleton_opposed_guard_with_two_dependencies_sevenResidual
    P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga K0 sp P.frame
    X Y D E (L.am r) (L.am r') (L.dm a) (L.dm d) (L.ai r) (L.ad a r)
    (L.aa r' r (Ne.symm rr)) (fun i=>Ne.symm (L.ad a r' i)) (L.ad d r) (Ne.symm de)
    v ω (L.az r') (L.dz a) (L.dz d) (P.pk r) pbS (P.c r) (P.cp r) (P.op r)
    (L.l r') (L.lp r') (L.lz r') wz wz' b c bp cp pv qv (pA r) (L.dp a) (L.eo r a)
    C (fun i=>L.am (ix i)) (fun i=>L.aa _ _ (kr i)) (fun i j=>Ne.symm (L.ad a (ix i) j)) (fun i=>L.az (ix i)) (fun i=>L.l (ix i)) (fun i=>L.lp (ix i)) (fun i=>L.lz (ix i))
    (fun z xW u d xY xC e=>kills z xW u (xY 0) (fun i=>xC i 0) d e) P.iw P.iv
  let Tσ := fun (X : Nat→R) (a : R) (h : RealConverges X a)=>limit_along_strict_steps X a h σ ss
  let fσ := physical_mixed_frame_along_strict_steps Z P.W P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga σ ss P.frame
  let paS := (simplex_covering_from_opposite_pair_sevenResidual (P.pk r) (P.c r) (P.op r)).rebase σ ss
  let pb' := (P.pk r').rebase σ ss
  obtain ⟨τ,ts,β,βp,βm,G2⟩ := fixed_pair_singleton_opposed_guard_with_two_dependencies_sevenResidual
    (fun t=>P.W (σ t)) P.W0 (fun i j=>Tσ _ _ (P.WL i j)) (fun t=>Z (σ t)) P.o
    (fun D=>D∈base) (fun t=>s (σ t)) K P.H P.Q P.Sa P.Ga K0 (fun t=>sp _) fσ
    Y X E D (L.am r') (L.am r) (L.dm d) (L.dm a) (L.ai r') (L.ad d r')
    (L.aa r r' rr) (fun i=>Ne.symm (L.ad d r i)) (L.ad a r') de
    v ω (L.az r) (L.dz d) (L.dz a) pb' paS (P.c r') (P.cp r') (P.op r')
    (L.l r) (L.lp r) (L.lz r) wz' wz c b cp bp qv pv (pA r') (L.dp d) (L.eo r' d)
    C (fun i=>L.am (ix i)) (fun i=>L.aa _ _ (kr' i)) (fun i j=>Ne.symm (L.ad d (ix i) j)) (fun i=>L.az (ix i)) (fun i=>L.l (ix i)) (fun i=>L.lp (ix i)) (fun i=>L.lz (ix i))
    (fun z xW u e xX xC d=>kills z xW (xX 0) u (fun i=>xC i 0) d e)
    (fun D h=>Tσ _ _ (P.iw D h)) (fun D h j=>Tσ _ _ (P.iv D h j))
  let ψ := fun t=>σ (τ t)
  have ps := strict_steps_compose_sequences σ τ ss ts
  let a0 := fun t=>α (τ t)
  let p := (Classical.choice G1).along τ ts
  let q := Classical.choice G2
  let pc := fun i=>(P.pk (ix i)).rebase ψ ps
  let pC := fun i=>(pc i).toZeroMergedSevenResidual (fun t=>sp (ψ t)) (kw _ (kr i) (kr' i)) (kv _ (kr i) (kr' i))
  let w := fun t=>five_double_regular_weights (a0 t) (β t) (fun j=>(pc j).α t)
  let X' := appendReservedOwner X D
  let Y' := appendReservedOwner Y E
  have agX i : X' i∈base := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>X' i∈base)
    (fun i=>by simpa only [X',append_reserved_owner_left] using L.am r i)
    (fun i=>by simpa only [X',append_reserved_owner_right] using L.dm a) i
  have agY i : Y' i∈base := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>Y' i∈base)
    (fun i=>by simpa only [Y',append_reserved_owner_left] using L.am r' i)
    (fun i=>by simpa only [Y',append_reserved_owner_right] using L.dm d) i
  have dX Q (ha : ∀ i,Q≠X i) (he : Q≠D) i : Q≠X' i := Fin.addCases (m:=2) (n:=1)
    (motive:=fun i=>Q≠X' i) (fun i=>by simpa only [X',append_reserved_owner_left] using ha i)
    (fun i=>by simpa only [X',append_reserved_owner_right] using he) i
  have dY Q (ha : ∀ i,Q≠Y i) (he : Q≠E) i : Q≠Y' i := Fin.addCases (m:=2) (n:=1)
    (motive:=fun i=>Q≠Y' i) (fun i=>by simpa only [Y',append_reserved_owner_left] using ha i)
    (fun i=>by simpa only [Y',append_reserved_owner_right] using he) i
  have YX i j : Y' i≠X' j := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>Y' i≠X' j)
    (fun i=>by simpa only [Y',append_reserved_owner_left] using dX _ (L.aa _ _ (Ne.symm rr) i) (Ne.symm (L.ad a r' i)) j)
    (fun i=>by simpa only [Y',append_reserved_owner_right] using dX _ (L.ad d r) (Ne.symm de) j) i
  have CX h i j : C h i≠X' j := dX _ (L.aa _ _ (kr h) i) (Ne.symm (L.ad a (ix h) i)) j
  have CY h i j : C h i≠Y' j := dY _ (L.aa _ _ (kr' h) i) (Ne.symm (L.ad d (ix h) i)) j
  have sw i : ∀ j,A i j∈base :=
    Fin.cases (motive:=fun i=>∀ j,A i j∈base) agX
      (fun i=>Fin.cases (motive:=fun i=>∀ j,A i.succ j∈base) agY (fun i=>L.am (ix i)) i) i
  have fd0 i h : ∀ j,F i≠A h j :=
    Fin.cases (motive:=fun h=>∀ j,F i≠A h j) (dX _ (fa i r) (Ne.symm (df a i)))
      (fun h=>Fin.cases (motive:=fun h=>∀ j,F i≠A h.succ j)
        (dY _ (fa i r') (Ne.symm (df d i))) (fun j=>fa i (ix j)) h) h
  have distinct : ∀ i j,i≠j→∀ a b,A i a≠A j b := by
    intro i j
    refine Fin.cases (motive:=fun i=>i≠j→∀ a b,A i a≠A j b) ?_ ?_ i
    · refine Fin.cases (motive:=fun j=>0≠j→∀ a b,A 0 a≠A j b) (fun e=>False.elim (e rfl)) ?_ j
      intro j
      refine Fin.cases (motive:=fun j=>0≠j.succ→∀ a b,A 0 a≠A j.succ b)
        (fun _ a b=>Ne.symm (YX b a)) (fun j _ a b=>Ne.symm (CX j b a)) j
    · intro i
      refine Fin.cases (motive:=fun j=>i.succ≠j→∀ a b,A i.succ a≠A j b) ?_ ?_ j
      · exact Fin.cases (motive:=fun i=>i.succ≠0→∀ a b,A i.succ a≠A 0 b)
          (fun _ a b=>YX a b) (fun i _ a b=>CX i a b) i
      · intro j
        refine Fin.cases (motive:=fun i=>i.succ≠j.succ→∀ a b,A i.succ a≠A j.succ b) ?_ ?_ i
        · refine Fin.cases (motive:=fun j=>(0:Fin 4).succ≠j.succ→∀ a b,A (0:Fin 4).succ a≠A j.succ b)
            (fun e=>False.elim (e rfl)) (fun j _ a b=>Ne.symm (CY j b a)) j
        · intro i
          refine Fin.cases (motive:=fun j=>i.succ.succ≠j.succ→∀ a b,A i.succ.succ a≠A j.succ b)
            (fun _ a b=>CY i a b) ?_ j
          intro j h a b
          exact L.aa _ _ (fun e=>h (congrArg (fun u : Fin 3=>u.succ.succ) (ixI e))) a b

  have w0 t i : ∀ j,0≤w t i j := Fin.cases (motive:=fun i=>∀ j,0≤w t i j)
    (fun j=>le_of_lt (αp _ j)) (fun i=>Fin.cases (motive:=fun i=>∀ j,0≤w t i.succ j)
      (fun j=>le_of_lt (βp t j)) (fun i j=>le_of_lt ((pc i).ap t j)) i) i
  have w1 t i : finSum (w t i)=1 := Fin.cases (motive:=fun i=>finSum (w t i)=1)
    (αm (τ t)) (fun i=>Fin.cases (motive:=fun i=>finSum (w t i.succ)=1) (βm t) (fun i=>(pc i).am t) i) i
  have pk i : ZeroMergedBlockCrossPacket (fun t=>P.W (ψ t)) (fun t=>Z (ψ t)) P.o (fun D=>D∈base)
      (fun t=>s (ψ t)) K P.Sa (A i) (fun t=>w t i) :=
    Fin.cases (motive:=fun i=>ZeroMergedBlockCrossPacket (fun t=>P.W (ψ t)) (fun t=>Z (ψ t)) P.o
      (fun D=>D∈base) (fun t=>s (ψ t)) K P.Sa (A i) (fun t=>w t i)) p
      (fun i=>Fin.cases (motive:=fun i=>ZeroMergedBlockCrossPacket (fun t=>P.W (ψ t)) (fun t=>Z (ψ t)) P.o
        (fun D=>D∈base) (fun t=>s (ψ t)) K P.Sa (A i.succ) (fun t=>w t i.succ)) q pC i) i
  exact ⟨ψ,ps,a0,β,(fun t=>αp _),fun t=>αm _,βp,βm,
    zero_merged_block_family_scores (fun t=>P.W (ψ t)) (fun t=>Z (ψ t)) P.o (fun D=>D∈base)
      (fun t=>s (ψ t)) K P.Sa (fun t=>sp _) five_double_regular_group_arity A F sw fg distinct fd0
      (fun i j=>by simpa only [fy] using limit_along_strict_steps _ _ (P.yf i j) ψ ps) w w0 w1 pk⟩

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
