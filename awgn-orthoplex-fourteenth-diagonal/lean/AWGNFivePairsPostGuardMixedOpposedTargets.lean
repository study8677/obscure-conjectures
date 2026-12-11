import AWGNFourteenthFivePairSelectors
import AWGNPhysicalCenteredSimplexPacketSevenResidual
import AWGNPreparedAndCenteredOpposedClosedSeven
import AWGNFiveCoreGuardAndLineSpanning
import AWGNSimplexCoveringPairAdapterSevenResidual
import AWGNStableGroupWitnessFromHead
import AWGNTenthActualFourPairsEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 22000000 in
theorem five_pairs_post_guard_mixed_opposed_targets_seven {m n f : Nat}
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin 5→Fin 2→CentroidBlock m) (ag : ∀ i j,good (A i j)) (ai : ∀ i,Function.Injective (A i))
    (aa : ∀ i j,i≠j→∀ u w,A i u≠A j w)
    (D : CentroidBlock m) (dg : good D) (da : ∀ i j,D≠A i j)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i))
    (fa : ∀ i j u,F i≠A j u) (fd : ∀ i,D≠F i)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (az : ∀ i j,ω (A i j)=0) (l : Fin 5→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (cA : Fin 5→R) (cp : ∀ i,0<cA i) (op : ∀ i j,v (A i 1) j= -(cA i*v (A i 0) j))
    (ep : ∀ i,0<dot (v (A i 0)) (v (A i 0))) (dp : 0<dot (v D) (v D))
    (ei : CoordinateIndependent (fun i=>v (A i 1))) (de : ∀ i,dot (v (A i 1)) (v D)=0)
    (ao : ∀ i j,i≠j→dot (v (A i 1)) (v (A j 1))=0)
    (pk : ∀ i,PairCoveringCompactOnUniversalResidual W W0 Z o good (A i) s K S v id)
    (r j : Fin 5) (rj : r≠j) (jz : (pk j).weight=0)
    (pE : ∀ i,dot (v (A i 1)) (pk j).val=0) (pD : dot (v D) (pk j).val=0)
    (act : ActivatedSimplexGuards W Z o good s K H Q S G fr (appendReservedOwner (A r) D)
      (joinVectors (fun _ : Fin 1=>v (A r 1)) (fun _ : Fin 1=>v D)))
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (P : Nat→Fin (n+7)→R) (κ : Nat→R) (kp : ∀ t,0<κ t) (κL : RealConverges κ 0)
    (x : Fin (n+7)→R) (c : R) (cpos : 0<c) (anti : x=(fun i=> -(c*(pk j).val i))) :
    let M := appendReservedOwner (A r) D
    let τ := fun t=>act.σ (σ t)
    let U := fun t=>coordinates (fun i=>Z (τ t) (M i)) (act.θ (σ t))
    let V := fun t=>coordinates (fun i=>Z (τ t) (A j i)) ((pk j).α (τ t))
    let Pj := fun t=>orthogonalResidual (fun k=>W (τ t) ((pk j).p k)) ((pk j).h (τ t)) (V t)
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ a,RealConverges (fun t=>κ t*P t a) (x a)) →
    (∀ a,RealConverges (fun t=>κ t*orthogonalResidual (W (τ t)) (fr.2.2.2.2.2.2.2.1 (τ t)) (U t) a) (x a)) →
    RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Pj t)) K →
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    (∀ i,i≠r→i≠j→∀ h,RealConverges (fun t=>orthogonalResidual (fun k=>W (τ t) ((pk i).p k))
      ((pk i).h (τ t)) (coordinates (fun k=>Z (τ t) (A i k)) ((pk i).α (τ t))) h) 0) →
    (∀ i j,RealConverges (fun t=>Z (τ t) (F i) j) 0) →
    Nonempty (StableGroupTargetWitness 4 good Z F) := by
  classical
  intro M τ U V Pj inv pl xG rel iw iv zero fz
  let ix := spare_three_of_fiveSevenResidual r j
  have ir k : ix k≠r := (spare_three_of_five_validSevenResidual r j k rj).1
  have ij k : ix k≠j := (spare_three_of_five_validSevenResidual r j k rj).2
  have ii : Function.Injective ix := fun k h e=>spare_three_of_five_injectiveSevenResidual r j k h rj e
  let p := fun i=>simplex_covering_from_opposite_pair_sevenResidual (pk i) (cA i) (op i)
  let E := joinVectors (fun _ : Fin 1=>v (A r 1)) (fun _ : Fin 1=>v D)
  let q := (pk j).val
  let refs : Fin 4→Fin (n+7)→R := Fin.cases q (joinVectors E (fun _ : Fin 1=>v (A j 1)))
  have qn := physical_covering_val_nonzero_of_weight_zero (p j) jz
  have qp : 0<dot q q := by
    have ps := AwgnFieldProjection.dot_self_nonneg q
    apply Classical.byContradiction
    intro neg
    have z : dot q q=0 := by grind only
    obtain ⟨k,ne⟩ := qn
    exact ne (AwgnFieldProjection.dot_self_eq_zero _ z k)
  have nz : ∃ i,x i≠0 := by
    obtain ⟨i,ne⟩ := qn
    refine ⟨i,fun h=>ne ?_⟩
    have J:=congrFun anti i
    rw [h] at J
    have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show c≠0 by grind only)
    have B := congrArg (fun x:R=>x*(1/c)) J
    change (pk j).val i=0
    grind only
  have pos1 i : 0<dot (v (A i 1)) (v (A i 1)) := by
    rw [show v (A i 1)=(fun j=> (-(cA i))*v (A i 0) j) by funext j;rw [op];grind only,
      dot_scale_left_real,dot_scale_right_real]
    have H := AwgnFieldToolkit.mul_pos (cp i) (AwgnFieldToolkit.mul_pos (cp i) (ep i))
    grind only
  have vi : CoordinateIndependent refs := ordered_guard_opposed_probe_independent_seven
    (v (A r 1)) (v (A j 1)) (v D) q (pos1 r) (pos1 j) dp qp (ao r j rj) (de r) (pE r) (de j) (pE j) pD
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have norm D (h : good D) i : dot (W0 i) (v D)=0 := geom.2.1 _ h _ _
    (fun t=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (iv D h) i
  have span (x : Fin (n+7)→R) (xW : ∀ i,dot (W0 i) x=0) (xE : ∀ i,dot (refs i) x=0)
      (xB : ∀ i u,dot (v (A (ix i) u)) x=0) : x=(fun _=>0) := by
    apply five_core_guard_and_line_spanning_seven W0 (fun i=>v (A i 1)) (v D) q geom.1 ei dp qp
      (fun i j=>norm _ (ag j 1) i) (fun i=>norm _ dg i) de (pk j).Wval pE pD x xW
    · intro k
      rcases spare_three_of_five_coversSevenResidual r j k rj with h|h|⟨l,h⟩
      · subst k
        have eq := xE ((Fin.castAdd 1 (Fin.castAdd 1 (0:Fin 1))).succ)
        simpa only [refs,E,Fin.cases_succ,joinVectors,Fin.addCases_left] using eq
      · subst k
        have eq := xE ((Fin.natAdd 2 (0:Fin 1)).succ)
        simpa only [refs,Fin.cases_succ,joinVectors,Fin.addCases_right] using eq
      · rw [h];exact xB l 1
    · have eq := xE ((Fin.castAdd 1 (Fin.natAdd 1 (0:Fin 1))).succ)
      simpa only [refs,E,Fin.cases_succ,joinVectors,Fin.addCases_left,Fin.addCases_right] using eq
    · exact xE 0
  have mg i : good (M i) := Fin.addCases (motive:=fun i=>good (M i))
    (fun i=>by simpa only [M,append_reserved_owner_left] using ag r i)
    (fun _=>by simpa only [M,append_reserved_owner_right] using dg) i
  have mi : Function.Injective M := append_reserved_owner_injective _ _ (ai r) (fun i=>Ne.symm (da r i))
  have disM Y (ya : ∀ i,Y≠A r i) (yd : Y≠D) i : Y≠M i :=
    Fin.addCases (motive:=fun i=>Y≠M i)
      (fun j=>by simpa only [M,append_reserved_owner_left] using ya j)
      (fun _=>by simpa only [M,append_reserved_owner_right] using yd) i
  have ab i h : M i≠A j h := Ne.symm (disM _ (aa j r (Ne.symm rj) h) (Ne.symm (da j h)) i)
  obtain ⟨RB⟩ := physical_divergent_pair_centered_rates_sevenResidual W W0 WL Z o good (A j) (ag j) s K H Q S G fr
    v (pk j) jz (cA j) (cp j) (op j) (ep j) (fun i=>iv _ (ag j i))
  have eqV : (fun u : Fin 1=>v (A j u.succ))=(fun _=>v (A j 1)) := by
    funext u
    have hu : u=(0:Fin 1) := Subsingleton.elim _ _
    subst u
    rfl
  obtain ⟨ψ,ps,θ,θp,θm,ed⟩ := prepared_and_centered_opposed_closed_seven (fun _ : Fin 3=>1) W W0 WL Z o good s K H Q S G
    K0 sp fr M mg mi 0 E act (A j) (ag j) (ai j) ab v (p j) jz RB σ ss κ kp P κL x c cpos anti nz vi
    (fun i=>A (ix i)) (fun i=>ag (ix i))
    (fun i h=>disM _ (aa (ix i) r (ir i) h) (Ne.symm (da (ix i) h)))
    (fun i h=>aa (ix i) j (ij i) h) (fun i j ne=>aa (ix i) (ix j) (fun e=>ne (ii e)))
    ω (fun i=>az (ix i)) (fun i=>l (ix i)) (fun i=>lp (ix i)) (fun i=>lz (ix i))
    (fun i=>p (ix i)) F fg (fun i=>disM _ (fa i r) (Ne.symm (fd i))) (fun i=>fa i j) (fun i h=>fa i (ix h))
    (fun x wx ex bx=>span x wx (fun i=>by simpa only [refs,q,p,simplex_covering_from_opposite_pair_sevenResidual,eqV] using ex i) bx) pl xG rel iw iv (fun i=>zero (ix i) (ir i) (ij i)) fz
  let M' : Fin (3+2)→CentroidBlock m := Fin.addCases M (A j)
  have g' i : good (M' i) := Fin.addCases (motive:=fun i=>good (M' i))
    (fun i=>by simpa only [M',Fin.addCases_left] using mg i)
    (fun i=>by simpa only [M',Fin.addCases_right] using ag j i) i
  have d' i k l : M' i≠A (ix k) l := Fin.addCases (motive:=fun i=>M' i≠A (ix k) l)
    (fun i=>by simpa only [M',Fin.addCases_left] using Ne.symm (disM _ (aa (ix k) r (ir k) l) (Ne.symm (da (ix k) l)) i))
    (fun i=>by simpa only [M',Fin.addCases_right] using aa j (ix k) (Ne.symm (ij k)) i l) i
  have f' i k : M' i≠F k := Fin.addCases (motive:=fun i=>M' i≠F k)
    (fun i=>by simpa only [M',Fin.addCases_left] using Ne.symm (disM _ (fa k r) (Ne.symm (fd k)) i))
    (fun i=>by simpa only [M',Fin.addCases_right] using Ne.symm (fa k j i)) i
  exact stable_group_witness_from_head (fun _ : Fin 3=>1) good Z F M' (fun i=>A (ix i)) g' (fun i=>ag (ix i))
    d' (fun i j ne=>aa (ix i) (ix j) (fun e=>ne (ii e))) f' (fun i j k=>Ne.symm (fa k (ix i) j))
    ψ ps θ (fun t j=>(pk (ix j)).α (ψ t)) (fun t j=>le_of_lt (θp t j)) θm
    (fun t i j=>le_of_lt ((pk (ix i)).ap _ _)) (fun t i=>(pk (ix i)).am _) ed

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
