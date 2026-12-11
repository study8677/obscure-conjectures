import AWGNDualCenteredPhysicalSimplexOpposedHistoryFiveSixResidual
import AWGNStableGroupsAfterLastGuard
import AWGNFourCoreGuardAndLineSpanning
import AWGNSimplexCoveringPairAdapterSix

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 26000000 in
theorem four_pairs_post_guard_two_retained_targets_six {m n f : Nat}
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin 4→Fin 2→CentroidBlock m) (ag : ∀ i j,good (A i j)) (ai : ∀ i,Function.Injective (A i))
    (aa : ∀ i j,i≠j→∀ u w,A i u≠A j w)
    (D : CentroidBlock m) (dg : good D) (da : ∀ i j,D≠A i j)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j u,F i≠A j u) (fd : ∀ i,D≠F i)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+6)→R)
    (az : ∀ i j,ω (A i j)=0) (dz : ω D=0)
    (l : Fin 4→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (cA : Fin 4→R) (cp : ∀ i,0<cA i) (op : ∀ i j,v (A i 1) j= -(cA i*v (A i 0) j))
    (ep : ∀ i,0<dot (v (A i 0)) (v (A i 0))) (dp : 0<dot (v D) (v D))
    (ei : CoordinateIndependent (fun i=>v (A i 1))) (de : ∀ i,dot (v (A i 1)) (v D)=0)
    (ao : ∀ i j,i≠j→dot (v (A i 1)) (v (A j 1))=0)
    (pk : ∀ i,PairCoveringCompactOnFiveSixResidual W W0 Z o good (A i) s K S v id)
    (r j k t : Fin 4) (rj : r≠j) (rk : r≠k) (rt : r≠t) (jk : j≠k) (jt : j≠t) (kt : k≠t)
    (jz : (pk j).weight=0) (kz : (pk k).weight=0) (rz : (pk r).weight=0)
    (pE : ∀ i,dot (v (A i 1)) (pk k).val=0) (pD : dot (v D) (pk k).val=0)
    (c : R) (cpos : 0<c) (anti : ∀ i,(pk j).val i+c*(pk k).val i=0)
    (c0 : R) (c0p : 0<c0) (rep : (pk r).val=(fun i=> -(c0*v D i)))
    (γ : Nat→Fin 3→R) (γp : ∀ t i,0≤γ t i) (γm : ∀ t,finSum (γ t)=1)
    (head : PreparedBlockCrossBudget W Z o good s K S (appendReservedOwner (A r) D) γ) :
    let M := appendReservedOwner (A r) D
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    (∀ h,RealConverges (fun t=>orthogonalResidual (fun k=>W t (head.p k)) (head.hp t)
      (coordinates (fun k=>Z t (M k)) (γ t)) h) 0) →
    (∀ h,RealConverges (fun z=>orthogonalResidual (fun k=>W z ((pk t).p k)) ((pk t).h z)
      (coordinates (fun k=>Z z (A t k)) ((pk t).α z)) h) 0) →
    (∀ i j,RealConverges (fun t=>Z t (F i) j) 0) →
    Nonempty (StableGroupTargetWitness 3 good Z F) := by
  classical
  intro M inv iw iv zeroM zeroT zeroF
  let p := fun i=>simplex_covering_from_opposite_pair_six (pk i) (cA i) (op i)
  let q := (pk k).val
  let E : Fin 3→Fin (n+6)→R := Fin.cases q (joinVectors (fun j' : Fin 1=>v (A j j'.succ)) (fun k' : Fin 1=>v (A k k'.succ)))
  let N : Fin 4→CentroidBlock m := Fin.addCases (m:=2) (n:=2) (motive:=fun _=>CentroidBlock m) (A j) (A k)
  have qn := physical_covering_val_nonzero_of_weight_zero (p k) kz
  have qp : 0<dot q q := by
    have ps := AwgnFieldProjection.dot_self_nonneg q
    apply Classical.byContradiction
    intro neg
    have z : dot q q=0 := by grind only
    obtain ⟨i,ne⟩ := qn
    exact ne (AwgnFieldProjection.dot_self_eq_zero _ z i)
  have pos1 i : 0<dot (v (A i 1)) (v (A i 1)) := by
    rw [show v (A i 1)=(fun j=> (-(cA i))*v (A i 0) j) by funext j;rw [op];grind only,
      dot_scale_left_real,dot_scale_right_real]
    have H := AwgnFieldToolkit.mul_pos (cp i) (AwgnFieldToolkit.mul_pos (cp i) (ep i))
    grind only
  have line1 (u : Fin 1) : u.succ=(1:Fin 2) := by
    have z : u=(0:Fin 1) := Subsingleton.elim _ _
    subst u
    rfl
  have EI : CoordinateIndependent E := by
    have ep : CoordinateIndependent (joinVectors (fun j' : Fin 1=>v (A j j'.succ)) (fun k' : Fin 1=>v (A k k'.succ))) :=
      AwgnFieldProjection.independent_orthogonal_join _ _
        (by simpa only [line1] using one_row_independent_of_positive _ (pos1 j))
        (by simpa only [line1] using one_row_independent_of_positive _ (pos1 k))
        (fun i l=>by exact (by simpa only [line1] using ao j k jk))
    exact independent_orthogonal_cons _ _ qp ep (Fin.addCases (motive:=fun i=>dot q
      (joinVectors (fun j' : Fin 1=>v (A j j'.succ)) (fun k' : Fin 1=>v (A k k'.succ)) i)=0)
      (fun i=>by simpa only [joinVectors,Fin.addCases_left,line1,dot_comm q] using pE j)
      (fun i=>by simpa only [joinVectors,Fin.addCases_right,line1,dot_comm q] using pE k))
  obtain ⟨Rj⟩ := physical_divergent_pair_centered_rates_six W W0 WL Z o good (A j) (ag j) s K H Q S G fr
    v (pk j) jz (cA j) (cp j) (op j) (ep j) (fun i=>iv _ (ag j i))
  obtain ⟨Rk⟩ := physical_divergent_pair_centered_rates_six W W0 WL Z o good (A k) (ag k) s K H Q S G fr
    v (pk k) kz (cA k) (cp k) (op k) (ep k) (fun i=>iv _ (ag k i))
  have NI : Function.Injective N := fin_join_injective_disjoint _ _ (ai j) (ai k) (aa j k jk)
  obtain ⟨J,θ,g,cal,gp,θp,θm,rate,probe,small,sr,hist,room,calL⟩ :=
    dual_centered_physical_simplex_opposed_history_fiveSixResidual W W0 WL Z o good s K H Q S G K0 sp fr
      (A j) (A k) (ag j) (ag k) NI v (p j) (p k) Rj Rk c cpos anti jz kz EI
  let act : ActivatedSimplexGuards W Z o good s K H Q S G fr N E :=
    ⟨(fun t=>t+J),(fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J),θ,θp,θm,rate,probe,g,gp,small,sr,hist,cal,calL,room⟩
  have ng i : good (N i) := Fin.addCases (m:=2) (n:=2) (motive:=fun i=>good (N i))
    (fun i=>by simpa only [N,Fin.addCases_left] using ag j i)
    (fun i=>by simpa only [N,Fin.addCases_right] using ag k i) i
  have disN Y (yj : ∀ i,Y≠A j i) (yk : ∀ i,Y≠A k i) i : Y≠N i :=
    Fin.addCases (m:=2) (n:=2) (motive:=fun i=>Y≠N i)
      (fun i=>by simpa only [N,Fin.addCases_left] using yj i)
      (fun i=>by simpa only [N,Fin.addCases_right] using yk i) i
  have disM Y (yr : ∀ i,Y≠A r i) (yd : Y≠D) i : Y≠M i :=
    Fin.addCases (motive:=fun i=>Y≠M i)
      (fun i=>by simpa only [M,append_reserved_owner_left] using yr i)
      (fun i=>by simpa only [M,append_reserved_owner_right] using yd) i
  let bs : Fin 2→Nat := Fin.cases 2 (fun _=>1)
  let B : (i : Fin 2)→Fin (bs i+1)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (bs i+1)→CentroidBlock m) M (fun _=>A t)
  let ba : Nat→(i : Fin 2)→Fin (bs i+1)→R := fun z=>
    Fin.cases (motive:=fun i=>Fin (bs i+1)→R) (γ z) (fun _=>(pk t).α z)
  let pb : ∀ i,PreparedBlockCrossBudget W Z o good s K S (B i) (fun z=>ba z i) :=
    Fin.cases (motive:=fun i=>PreparedBlockCrossBudget W Z o good s K S (B i) (fun z=>ba z i))
      head (fun _=>(p t).asCrossBudget sp)
  have mg i : good (M i) := Fin.addCases (motive:=fun i=>good (M i))
    (fun i=>by simpa only [M,append_reserved_owner_left] using ag r i)
    (fun i=>by simpa only [M,append_reserved_owner_right] using dg) i
  have mb u w : M u≠A t w := Ne.symm (disM _ (aa t r (Ne.symm rt) w) (Ne.symm (da t w)) u)
  have mN i : ∀ u,M i≠N u := Fin.addCases (motive:=fun i=>∀ u,M i≠N u)
    (fun i=>by simpa only [M,append_reserved_owner_left] using disN _ (aa r j rj i) (aa r k rk i))
    (fun i=>by simpa only [M,append_reserved_owner_right] using disN _ (da j) (da k)) i
  let core : Fin 2→Fin 2→CentroidBlock m := Fin.cases (A r) (fun _ : Fin 1=>A t)
  let β : Fin 2→Fin 2→R := Fin.cases (l r) (fun _ : Fin 1=>l t)
  let old := HistoricalGuardSponsor.ofCover (p r) (ag r) sp (v D) c0 c0p rz rep
  have geo := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have norm D (dg : good D) i : dot (W0 i) (v D)=0 := geo.2.1 _ dg _ _
    (fun t=>le_of_lt (compact_weight_positive _ _)) (fun t=>compact_weight_profile_mass _ _) (iv D dg) i
  have span (x : Fin (n+6)→R) (xW : ∀ i,dot (W0 i) x=0) (xE : ∀ i,dot (E i) x=0)
      (xC : ∀ i (j : Fin 2),dot (v (core i j)) x=0) (xD : ∀ _ : Fin 1,dot (v D) x=0) : x=(fun _=>0) := by
    apply four_core_guard_and_line_spanning_six W0 (fun i=>v (A i 1)) (v D) q geo.1 ei dp qp
      (fun i j=>norm _ (ag j 1) i) (norm _ dg) de (pk k).Wval pE pD x xW _ (xD 0) (xE 0)
    intro i
    by_cases h : i=r
    · subst i;exact xC 0 1
    by_cases h' : i=t
    · subst i;exact xC 1 1
    by_cases hj : i=j
    · subst i
      simpa only [E,Fin.cases_succ,joinVectors,Fin.addCases_left,line1] using xE ((Fin.castAdd 1 (0:Fin 1)).succ)
    have ik : i=k := by
      have hv (a b : Fin 4) (h : a≠b) : a.val≠b.val := fun e=>h (Fin.ext e)
      have h1:=hv _ _ h;have h2:=hv _ _ h';have h3:=hv _ _ hj
      have h4:=hv _ _ rj;have h5:=hv _ _ rk;have h6:=hv _ _ rt
      have h7:=hv _ _ jk;have h8:=hv _ _ jt;have h9:=hv _ _ kt
      have a:=i.isLt;have b:=j.isLt;have c:=k.isLt;have d:=r.isLt;have e:=t.isLt
      exact Fin.ext (by omega)
    subst i
    simpa only [E,Fin.cases_succ,joinVectors,Fin.addCases_right,line1] using xE ((Fin.natAdd 1 (0:Fin 1)).succ)
  refine stable_groups_after_last_guard_six bs (fun _ : Fin 2=>2) W W0 WL Z o good s K H Q S G sp fr
    N ng NI E act B ?_ ?_ ?_ ba ?_ ?_ pb ?_ F fg fi (fun i=>disN _ (fa i j) (fa i k)) ?_ zeroF
    core ?_ v ω ?_ ?_ β ?_ ?_
    (fun _ : Fin 1=>D) (fun _=>dg) (fun _=>dz) (fun _=>disN _ (da j) (da k))
    (fun _=>old) (fun _ i=>disN _ (aa r j rj i) (aa r k rk i)) span iw iv
  · exact Fin.cases (motive:=fun i=>∀ j,good (B i j)) mg (fun _=>ag t)
  · exact Fin.cases (motive:=fun i=>∀ j u,B i j≠N u) mN (fun _ j=>disN _ (aa t _ (Ne.symm jt) j) (aa t _ (Ne.symm kt) j))
  · intro i j ne
    refine Fin.cases (motive:=fun i=>i≠j→∀ u w,B i u≠B j w) ?_ ?_ i ne
    · exact Fin.cases (motive:=fun j=>0≠j→∀ u w,B 0 u≠B j w) (fun h=>(h rfl).elim) (fun _ _=>mb) j
    · intro i
      exact Fin.cases (motive:=fun j=>i.succ≠j→∀ u w,B i.succ u≠B j w) (fun _ u w=>Ne.symm (mb w u))
        (fun k ne=>(ne (congrArg Fin.succ (Subsingleton.elim i k))).elim) j
  · intro z i
    exact Fin.cases (motive:=fun i=>∀ j,0≤ba z i j) (γp z) (fun _ j=>le_of_lt ((pk t).ap z j)) i
  · intro z i
    exact Fin.cases (motive:=fun i=>finSum (ba z i)=1) (γm z) (fun _=>(pk t).am z) i
  · intro i
    exact Fin.cases (motive:=fun i=>∀ j,RealConverges (fun z=>orthogonalResidual (fun k=>W z ((pb i).p k)) ((pb i).hp z)
      (coordinates (fun k=>Z z (B i k)) (ba z i)) j) 0) zeroM (fun _=>zeroT) i
  · intro i
    exact Fin.cases (motive:=fun j=>∀ k,F i≠B j k) (disM _ (fa i r) (Ne.symm (fd i))) (fun _=>fa i t)
  · exact Fin.cases (motive:=fun i=>∀ j,good (core i j)) (ag r) (fun _=>ag t)
  · exact Fin.cases (motive:=fun i=>∀ j,ω (core i j)=0) (az r) (fun _=>az t)
  · exact Fin.cases (motive:=fun i=>∀ j k,core i j≠N k)
      (fun i=>disN _ (aa r j rj i) (aa r k rk i)) (fun _ i=>disN _ (aa t j (Ne.symm jt) i) (aa t k (Ne.symm kt) i))
  · exact Fin.cases (motive:=fun i=>∀ j,0<β i j) (lp r) (fun _=>lp t)
  · exact Fin.cases (motive:=fun i=>coordinates (fun j=>v (core i j)) (β i)=(fun _=>0)) (lz r) (fun _=>lz t)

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
