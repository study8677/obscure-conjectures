import AWGNThreeSimplexRankOneDoubleClosedFive
import AWGNIndependentOrthogonalCons
import AWGNThreePairsOneRegularMultiRoutes
import AWGNFourNonacuteNormalRays
import AWGNDualCenteredPhysicalSimplexOpposedReadyFive
import AWGNOpposedGuardTwoDependenciesPacketFive
import AWGNOpposedTwoMacroGuardsPacketFive
import AWGNThreePairTwoPolarFullSpan
import AWGNTwoHeterogeneousZeroTarget
import AWGNPairSingletonFirstMergeFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 22000000 in
theorem ThreePairsOneRegularMultiMacroPacket.two_opposed_lanes_closed {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {A : Fin 3→Fin 2→CentroidBlock m} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : ThreePairsOneRegularMultiMacroPacket base ω v A F y Z s K)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (ag : ∀ i j,A i j∈base) (ai : ∀ i,Function.Injective (A i))
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (fg : ∀ i,F i∈base) (fd : ∀ i j k,F i≠A j k)
    (az : ∀ i j,ω (A i j)=0) (ep : ∀ i,0<dot (v (A i 0)) (v (A i 0)))
    (l : Fin 3→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (D : CentroidBlock m) (dg : D∈base) (dz : ω D=0) (dp : 0<dot (v D) (v D))
    (da : ∀ i j,D≠A i j) (df : ∀ i,D≠F i)
    (EI : CoordinateIndependent (fun i=>v (A i 1)))
    (DE : ∀ i,dot (v (A i 1)) (v D)=0) (DE0 : ∀ i,dot (v (A i 0)) (v D)=0)
    (pairOr : ∀ i j,i≠j→dot (v (A i 1)) (v (A j 1))=0)
    (r t k : Fin 3) (rt : r≠t) (kr : k≠r) (kt : k≠t)
    (rz : (P.pk r).weight=0) (tz : (P.pk t).weight=0) (kz : (P.pk k).weight=0)
    (ab : OpposedNormalRays (P.pk r).val (P.pk t).val)
    (ke : OpposedNormalRays (v D) (P.pk k).val)
    (Qorth : ∀ i,dot (v (A i 1)) (P.pk t).val=0)
    (QD : dot (P.pk t).val (v D)=0)
    (fzero : ∀ i,y i=(fun _=>0)) :
    let U : Fin 4→CentroidBlock m := Fin.addCases (m:=2) (n:=2) (motive:=fun _=>CentroidBlock m) (A r) (A t)
    let V := appendReservedOwner (A k) D
    ∃ σ,StrictSteps σ ∧ ∃ α : Nat→Fin 4→R,∃ β : Nat→Fin 3→R,
      (∀ t i,0<α t i) ∧ (∀ t,finSum (α t)=1) ∧
      (∀ t i,0<β t i) ∧ (∀ t,finSum (β t)=1) ∧
      HasTargetDotEdges (2+f) (fun t=>Fin.addCases (m:=2)
        (Fin.cases (coordinates (fun i=>Z (σ t) (U i)) (α t))
          (fun _ : Fin 1=>coordinates (fun i=>Z (σ t) (V i)) (β t)))
        (fun i=>Z (σ t) (F i))) := by
  intro U V
  let good := fun D=>D∈base
  let E0 := fun i : Fin 3=>v (A i 1)
  let q := (P.pk t).val
  let pol : Fin 2→Fin (n+5)→R := Fin.cases q (fun _ : Fin 1=>v D)
  let side : Fin 2→Fin (n+5)→R := Fin.cases (v (A r 1)) (fun _ : Fin 1=>v (A t 1))
  let E : Fin 3→Fin (n+5)→R := Fin.cases (motive:=fun _ : Fin 3=>Fin (n+5)→R) q
    (Fin.addCases (motive:=fun _=>Fin (n+5)→R) (fun i : Fin 1=>v (A r i.succ)) (fun i : Fin 1=>v (A t i.succ)))
  let E' : Fin 2→Fin (n+5)→R := Fin.cases (v (A k 1)) (fun _ : Fin 1=>v D)
  have ex : E=Fin.cases q side := by
    funext i
    have h : ∀ i : Fin 3,i=0∨i=1∨i=2 := by decide
    rcases h i with a|a|a <;> subst i <;> rfl
  let pS := fun i=>simplex_covering_from_opposite_pair_five (P.pk i) (P.c i) (P.op i)
  have QP : 0<dot q q := by
    have nz : ∃ j,q j≠0 := physical_covering_val_nonzero_of_weight_zero (pS t) tz
    obtain ⟨j,nz⟩ := nz
    have nn := AwgnFieldProjection.dot_self_nonneg q
    have J : dot q q≠0 := fun h=>nz (AwgnFieldProjection.dot_self_eq_zero q h j)
    grind only
  have PolI : CoordinateIndependent pol := independent_orthogonal_cons q _ QP
    (one_row_independent_of_positive _ dp) (fun _=>QD)
  have vop i : 0<dot (E0 i) (E0 i) := by
    change 0<dot (v (A i 1)) (v (A i 1))
    have E : v (A i 1)=(fun j=>(-P.c i)*v (A i 0) j) := by funext j;rw [P.op];grind only
    rw [E,dot_scale_left_real,dot_scale_right_real]
    have H := AwgnFieldToolkit.mul_pos (AwgnFieldToolkit.mul_pos (P.cp i) (P.cp i)) (ep i)
    grind only
  have sideI : CoordinateIndependent side := independent_orthogonal_cons (v (A r 1)) _ (vop r)
    (one_row_independent_of_positive _ (vop t)) (fun _=>pairOr r t rt)
  have EInd : CoordinateIndependent E := by
    rw [ex]
    apply independent_orthogonal_cons q side QP sideI
    intro i
    exact Fin.cases (motive:=fun i=>dot q (side i)=0)
      ((dot_comm _ _).trans (Qorth r)) (fun _=>(dot_comm _ _).trans (Qorth t)) i
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.Sa P.Ga P.frame
  have norm X (hx : good X) i : dot (P.W0 i) (v X)=0 := geo.2.1 _ hx _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ hx) i
  have kills x (xW : ∀ i,dot (P.W0 i) x=0)
      (er : dot (v (A r 1)) x=0) (et : dot (v (A t 1)) x=0) (ek : dot (v (A k 1)) x=0)
      (Qx : dot q x=0) (Dx : dot (v D) x=0) : x=(fun _=>0) := by
    apply three_pair_two_polar_full_span P.W0 E0 pol geo.1 EI PolI (fun i j=>norm _ (ag j 1) i)
      ?_ ?_ x xW ?_ ?_
    · intro i j
      exact Fin.cases (motive:=fun j=>dot (P.W0 i) (pol j)=0) ((P.pk t).Wval i) (fun _=>norm _ dg i) j
    · intro i j
      exact Fin.cases (motive:=fun j=>dot (E0 i) (pol j)=0) (Qorth i) (fun _=>DE i) j
    · intro i
      rcases three_distinct_fin_three_cover r t k i rt kr kt with h|h|h
      · rw [h]; exact er
      · rw [h]; exact et
      · rw [h]; exact ek
    · intro i
      exact Fin.cases (motive:=fun i=>dot (pol i) x=0) Qx (fun _=>Dx) i
  have abI : Function.Injective U := fin_join_injective_disjoint (A r) (A t) (ai r) (ai t) (dis r t rt)
  have ug i : good (U i) := Fin.addCases (m:=2) (n:=2) (motive:=fun i=>good (U i))
    (fun j=>by simpa only [U,Fin.addCases_left] using ag r j)
    (fun j=>by simpa only [U,Fin.addCases_right] using ag t j) i
  have vg i : good (V i) := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>good (V i))
    (fun j=>by simpa only [V,append_reserved_owner_left] using ag k j)
    (fun _=>by simpa only [V,append_reserved_owner_right] using dg) i
  have vi : Function.Injective V := append_reserved_owner_injective (A k) D (ai k) (fun i=>Ne.symm (da k i))
  have udis X (xr : ∀ j,X≠A r j) (xt : ∀ j,X≠A t j) i : X≠U i :=
    Fin.addCases (m:=2) (n:=2) (motive:=fun i=>X≠U i)
      (fun j=>by simpa only [U,Fin.addCases_left] using xr j)
      (fun j=>by simpa only [U,Fin.addCases_right] using xt j) i
  have vdis X (xk : ∀ j,X≠A k j) (xd : X≠D) i : X≠V i :=
    Fin.addCases (m:=2) (n:=1) (motive:=fun i=>X≠V i)
      (fun j=>by simpa only [V,append_reserved_owner_left] using xk j)
      (fun _=>by simpa only [V,append_reserved_owner_right] using xd) i
  have vU i j : V i≠U j := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>V i≠U j)
    (fun i=>by simpa only [V,append_reserved_owner_left] using udis _ (dis k r kr i) (dis k t kt i) j)
    (fun _=>by simpa only [V,append_reserved_owner_right] using udis _ (da r) (da t) j) i
  have rates i (z : (P.pk i).weight=0) :
      Nonempty (CenteredSimplexPhysicalRates P.W P.W0 Z P.o good (A i) s K P.H P.Q P.Sa P.Ga P.frame v (pS i)) :=
    physical_divergent_pair_centered_rates_five P.W P.W0 P.WL Z P.o good (A i) (ag i) s K P.H P.Q P.Sa P.Ga P.frame
      v (P.pk i) z (P.c i) (P.cp i) (P.op i) (ep i) (fun j=>P.iv _ (ag i j))
  obtain ⟨RA⟩ := rates r rz
  obtain ⟨RB⟩ := rates t tz
  obtain ⟨ratio,rp,re⟩ := opposed_normal_rays_swap _ _ ab
  have rel j : (pS r).val j+ratio*(pS t).val j=0 := by
    change (P.pk r).val j+ratio*(P.pk t).val j=0
    rw [re]
    grind only
  obtain ⟨J,α,αp,αm,αrate,αprobe⟩ := dual_centered_physical_simplex_opposed_ready_five
    P.W P.W0 P.WL Z P.o good s K P.H P.Q P.Sa P.Ga K0 sp P.frame
    (A r) (A t) (ag r) (ag t) abI v (pS r) (pS t) RA RB ratio rp rel rz tz EInd
  let ρ := fun t=>t+J
  have ρs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let Lρ := fun (f : Nat→R) (x : R) (h : RealConverges f x)=>limit_along_strict_steps f x h ρ ρs
  let fρ := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.Sa P.Ga ρ ρs P.frame
  let Cρ := (pS k).rebase ρ ρs
  obtain ⟨ratioD,ratioDp,ratioDe⟩ := ke
  have span1 x (xW : ∀ i,dot (P.W0 i) x=0) (xE : ∀ i,dot (E i) x=0)
      (xC : ∀ i,dot (v (A k i)) x=0) (_ : ∀ i,dot (v (A k i)) x=0) (Dx : dot (v D) x=0) :
      x=(fun _=>0) := kills x xW (xE 1) (xE 2) (xC 1) (xE 0) Dx
  obtain ⟨σ,ss,g1⟩ := opposed_guard_zero_merged_packet_two_dependencies_five (fun t=>P.W (ρ t)) P.W0
    (fun i j=>Lρ _ _ (P.WL i j)) (fun t=>Z (ρ t)) P.o good (fun t=>s (ρ t))
    K P.H P.Q P.Sa P.Ga (fun t=>sp _) fρ U ug abI α αp αm αrate E
    (A k) (ag k) (fun i=>udis _ (dis k r kr i) (dis k t kt i)) v ω (az k) (l k) (lp k) (lz k) Cρ
    D dg (udis _ (da r) (da t)) dz kz ratioD ratioDp ratioDe
    (A k) (ag k) (fun i=>udis _ (dis k r kr i) (dis k t kt i)) (az k) (l k) (lp k) (lz k)
    span1 αprobe (fun D h=>Lρ _ _ (P.iw D h)) (fun D h j=>Lρ _ _ (P.iv D h j))
  let ψ := fun t=>ρ (σ t)
  have ps := strict_steps_compose_sequences ρ σ ρs ss
  let Lψ := fun (f : Nat→R) (x : R) (h : RealConverges f x)=>limit_along_strict_steps f x h ψ ps
  let fψ := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.Sa P.Ga ψ ps P.frame
  let Cψ := (P.pk k).rebase ψ ps
  obtain ⟨J2,β,βp,βm,βrate,βprobe1,βprobe2⟩ := divergent_pair_with_regular_singleton_first_merge_five
    (fun t=>P.W (ψ t)) P.W0 (fun i j=>Lψ _ _ (P.WL i j)) (fun t=>Z (ψ t)) P.o good (fun t=>s (ψ t))
    K P.H P.Q P.Sa P.Ga K0 fψ (A k) D (ag k) dg (ai k) (da k) v ω dz Cψ (P.c k) (P.cp k) (P.op k)
    kz ratioD ratioDp ratioDe (ep k) dp (DE0 k)
    (fun D h=>Lψ _ _ (P.iw D h)) (fun D h j=>Lψ _ _ (P.iv D h j))
  let μ := fun t=>t+J2
  have μs : StrictSteps μ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J2
  let ζ := fun t=>ψ (μ t)
  have ζs := strict_steps_compose_sequences ψ μ ps μs
  let Lζ := fun (f : Nat→R) (x : R) (h : RealConverges f x)=>limit_along_strict_steps f x h ζ ζs
  let fζ := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.Sa P.Ga ζ ζs P.frame
  let Rζ := (pS r).rebase ζ ζs
  let Tζ := (pS t).rebase ζ ζs
  obtain ⟨ratioAB,ratioABp,ratioABe⟩ := ab
  have probe2 i j : dot (E' j)
      (orthogonalResidual (P.W (ζ i)) (P.frame.2.2.2.2.2.2.2.1 (ζ i))
        (coordinates (fun j=>Z (ζ i) (V j)) (β i)))=0 :=
    Fin.cases (motive:=fun j=>dot (E' j) (orthogonalResidual (P.W (ζ i)) (P.frame.2.2.2.2.2.2.2.1 (ζ i))
        (coordinates (fun j=>Z (ζ i) (V j)) (β i)))=0) (βprobe1 i) (fun _=>βprobe2 i) j
  have span2 x (xW : ∀ i,dot (P.W0 i) x=0) (xE : ∀ i,dot (E' i) x=0)
      (xR : ∀ i,dot (v (A r i)) x=0) (xT : ∀ i,dot (v (A t i)) x=0)
      (xG : dot (P.pk r).val x=0) : x=(fun _=>0) := by
    apply kills x xW (xR 1) (xT 1) (xE 0) ?_ (xE 1)
    have H : q=(fun j=>(-ratioAB)*(P.pk r).val j) := funext (fun j=>by
      change (P.pk t).val j=(-ratioAB)*(P.pk r).val j
      rw [ratioABe]
      grind only)
    rw [H,dot_scale_left_real,xG,AwgnFieldToolkit.mul_zero]
  obtain ⟨τ,ts,g2⟩ := opposed_two_macro_guards_zero_merged_block_packet_five (fun t=>P.W (ζ t)) P.W0
    (fun i j=>Lζ _ _ (P.WL i j)) (fun t=>Z (ζ t)) P.o good (fun t=>s (ζ t))
    K P.H P.Q P.Sa P.Ga (fun t=>sp _) fζ V vg vi β βp βm βrate E'
    (A r) (ag r) (fun i=>vdis _ (dis r k (Ne.symm kr) i) (Ne.symm (da r i))) v ω (az r) (l r) (lp r) (lz r)
    Rζ rz ratioAB ratioABp (A t) (ag t) (fun i=>vdis _ (dis t k (Ne.symm kt) i) (Ne.symm (da t i)))
    (az t) (l t) (lp t) (lz t) Tζ tz ratioABe span2 probe2
    (fun D h=>Lζ _ _ (P.iw D h)) (fun D h j=>Lζ _ _ (P.iv D h j))
  let χ := fun t=>ζ (τ t)
  have cs := strict_steps_compose_sequences ζ τ ζs ts
  let κ := fun t=>μ (τ t)
  have κs := strict_steps_compose_sequences μ τ μs ts
  let aF := fun t=>α (σ (κ t))
  let bF := fun t=>β (τ t)
  let p := (Classical.choice g1).along κ κs
  let qP := Classical.choice g2
  have yf i j : RealConverges (fun t=>Z (χ t) (F i) j) 0 := by
    have H := limit_along_strict_steps _ _ (P.yf i j) χ cs
    rwa [fzero i] at H
  exact ⟨χ,cs,aF,bF,(fun t=>αp _),(fun t=>αm _),(fun t=>βp _),(fun t=>βm _),
    two_heterogeneous_zero_merges_target_edges (fun t=>P.W (χ t)) (fun t=>Z (χ t)) P.o good (fun t=>s (χ t)) K P.Sa
      (fun t=>sp _) U V ug vg vU aF bF (fun t i=>le_of_lt (αp _ _)) (fun t i=>le_of_lt (βp _ _))
      (fun t=>αm _) (fun t=>βm _) p qP F fg (fun i=>udis _ (fd i r) (fd i t)) (fun i=>vdis _ (fd i k) (Ne.symm (df i))) yf⟩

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
