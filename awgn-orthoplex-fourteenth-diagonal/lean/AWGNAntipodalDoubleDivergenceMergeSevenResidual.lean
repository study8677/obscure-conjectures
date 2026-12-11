import AWGNAntipodalFamilyMergedTargetEdgesUniversalResidual
import AWGNPairCoveringRebaseUniversalResidual
import AWGNDualPairConvexProbeBalance
import AWGNThreeHeavyNormalProbeSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 16000000 in
theorem antipodal_pair_family_double_divergence_merge_sevenResidual {m n f k : Nat}
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A B : Fin 2→CentroidBlock m) (C : Fin k→Fin 2→CentroidBlock m) (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (cg : ∀ i j,good (C i j))
    (AB : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) A B))
    (CA : ∀ k i j,C k i≠A j) (CB : ∀ k i j,C k i≠B j)
    (CD : ∀ i j,i≠j→∀ a b,C i a≠C j b)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R) (cz : ∀ i j,ω (C i j)=0)
    (pa : PairCoveringCompactOnUniversalResidual W W0 Z o good A s K S v id)
    (pb : PairCoveringCompactOnUniversalResidual W W0 Z o good B s K S v id)
    (pc : ∀ i,PairCoveringCompactOnUniversalResidual W W0 Z o good (C i) s K S v id)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fc : ∀ i k j,F i≠C k j)
    (F0 : ∀ i j,RealConverges (fun t=>Z t (F i) j) 0)
    (la lb : R) (lap : 0<la) (lbp : 0<lb)
    (oppA : ∀ j,v (A 1) j= -(la*v (A 0) j)) (oppB : ∀ j,v (B 1) j= -(lb*v (B 0) j))
    (l : Fin k→Fin 2→R) (lp : ∀ k i,0<l k i) (lz : ∀ k,coordinates (fun i=>v (C k i)) (l k)=(fun _=>0))
    (x : Fin (n+7)→R) (a b : R) (xp : 0<dot x x) (ab : a*b<0)
    (wa0 : pa.weight=0) (wb0 : pb.weight=0) (wc : ∀ i,0<(pc i).weight)
    (va : ∀ j,pa.val j=a*x j) (vb : ∀ j,pb.val j=b*x j) (vc : ∀ i j,(pc i).val j=0)
    (ep : 0<dot (v (A 0)) (v (A 0))) (fp : 0<dot (v (B 0)) (v (B 0)))
    (ef : dot (v (A 0)) (v (B 0))=0) (ex : dot (v (A 0)) x=0) (fx : dot (v (B 0)) x=0)
    (span : ∀ y : Fin (n+7)→R,(∀ i,dot (W0 i) y=0)→dot (v (A 0)) y=0→dot (v (B 0)) y=0→
      dot x y=0→(∀ i j,dot (v (C i j)) y=0)→y=(fun _=>0)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ σ,StrictSteps σ ∧ ∃ θ : Nat→Fin 4→R,(∀ t i,0≤θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges ((k+f)+1) (fun t=>Fin.cases
        (coordinates (fun i=>Z (σ t) (Fin.addCases A B i)) (θ t))
        (Fin.addCases (fun k=>coordinates (fun i=>Z (σ t) (C k i)) ((pc k).α (σ t))) (fun i=>Z (σ t) (F i)))) := by
  intro inv invL vL
  let U := fun t=>coordinates (fun i=>Z t (A i)) (pa.α t)
  let V := fun t=>coordinates (fun i=>Z t (B i)) (pb.α t)
  let P := fun t=>orthogonalResidual (fun i=>W t (pa.p i)) (pa.h t) (U t)
  let Pr := fun t=>orthogonalResidual (fun i=>W t (pb.p i)) (pb.h t) (V t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  let u := fun t=>compactSiteWeight (fun _ : Fin 1=>Pr t) 0
  let hw := fr.2.2.2.2.2.2.2.1
  have wp t : 0<w t := compact_weight_positive _ _
  have up t : 0<u t := compact_weight_positive _ _
  have A0 : ∃ j,pa.val j≠0 := by
    by_cases H : ∃ j,pa.val j≠0
    · exact H
    · have V : pa.val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>H ⟨j,h⟩))
      have Z := pa.mass
      rw [wa0,V] at Z
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at Z
      grind only
  have B0 : ∃ j,pb.val j≠0 := by
    by_cases H : ∃ j,pb.val j≠0
    · exact H
    · have V : pb.val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>H ⟨j,h⟩))
      have Z := pb.mass
      rw [wb0,V] at Z
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at Z
      grind only
  have PA' := physical_opposite_pair_full_normalizer W W0 WL Z o good s K H Q S G fr A ag
    pa.p pa.h pa.α pa.ap pa.am w wp (fun i=>v (A i)) pa.val A0 pa.Wval la lap oppA ep pa.side pa.sideL
    (fun i=>vL _ (ag i)) pa.valL pa.sideOrth
  have PB' := physical_opposite_pair_full_normalizer W W0 WL Z o good s K H Q S G fr B bg
    pb.p pb.h pb.α pb.ap pb.am u up (fun i=>v (B i)) pb.val B0 pb.Wval lb lbp oppB fp pb.side pb.sideL
    (fun i=>vL _ (bg i)) pb.valL pb.sideOrth
  have PA : normalizedPhysicalPairPacket W hw (fun t i=>Z t (A i)) s pa.α w (v (A 0)) (fun j=>a*x j) := by
    unfold normalizedPhysicalPairPacket
    simpa only [va] using And.intro pa.ap PA'
  have PB : normalizedPhysicalPairPacket W hw (fun t i=>Z t (B i)) s pb.α u (v (B 0)) (fun j=>b*x j) := by
    unfold normalizedPhysicalPairPacket
    simpa only [vb] using And.intro pb.ap PB'
  obtain ⟨J,θ,γ,lam,mu,mix,ratio,mass,cmpA,cmpB,bal⟩ := dual_pair_convex_fixed_probe_balance W hw
    (fun t i=>Z t (A i)) (fun t i=>Z t (B i)) s pa.α pb.α pa.am pb.am w u wp up
    (v (A 0)) (v (B 0)) x a b ep fp xp ab ef ex fx PA PB
  have bn : b≠0 := by intro H;rw [H,AwgnFieldToolkit.mul_zero] at ab;grind only
  have qpos : 0< -(a/b) := by
    have H := AwgnFieldToolkit.mul_pos (show 0< -(a*b) by grind only)
      (inverse_positive_of_positive _ (show 0<b*b by
        by_cases P : 0<b
        · exact AwgnFieldToolkit.mul_pos P P
        · have H:=AwgnFieldToolkit.mul_pos (show 0< -b by grind only) (show 0< -b by grind only)
          grind only))
    have J := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) bn
    grind only
  let Aall : Fin 4→CentroidBlock m := fun i=>Fin.addCases (motive:=fun _=>CentroidBlock m) A B i
  let wt : Nat→Fin 4→R := fun t i=>Fin.addCases (motive:=fun _=>R) (θ t) (γ t) i
  let E : Fin 3→Fin (n+7)→R := Fin.cases (v (A 0)) (Fin.cases (v (B 0)) (fun _ : Fin 1=>x))
  let η := fun t=>t+J
  have es : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let LL := fun (Y : Nat→R) (c : R) (h : RealConverges Y c)=>limit_along_strict_steps Y c h η es
  let Fη := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G η es fr
  let pcη := fun i=>(pc i).rebase η es
  have ba i j : B i≠A j := by
    intro h
    have V := AB (show Aall (Fin.natAdd 2 i)=Aall (Fin.castAdd 2 j) by simpa only [Aall,Fin.addCases_right,Fin.addCases_left])
    have H := congrArg (fun i : Fin 4=>i.val) V
    change 2+i.val=j.val at H
    have _ := j.isLt
    omega
  have rel := covering_pair_relative_cross_universalResidual pa pb bg ba fr.2.1
  have deficit := nested_fine_macro_deficit_limit U V P Pr w u K pa.val pb.val (fun t=>le_of_lt (wp t)) (fun t=>le_of_lt (up t))
    (by rw [←wa0]; exact pa.weightL) (by rw [←wb0]; exact pb.weightL) pa.valL pb.valL rel
  have ia : Function.Injective A := fun i j h=>Fin.ext
    (congrArg (fun i : Fin 4=>i.val) (AB (show Aall (Fin.castAdd 2 i)=Aall (Fin.castAdd 2 j) by simpa only [Aall,Fin.addCases_left])))
  have ib : Function.Injective B := by
    intro i j h
    have E := AB (show Aall (Fin.natAdd 2 i)=Aall (Fin.natAdd 2 j) by simpa only [Aall,Fin.addCases_right])
    have H := congrArg (fun i : Fin 4=>i.val) E
    change 2+i.val=2+j.val at H
    exact Fin.ext (by omega)
  have cap := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have rate := balanced_pair_merge_entry_rates (fun t i=>Z (η t) (A i)) (fun t i=>Z (η t) (B i))
    (fun t=>pa.α (η t)) θ (fun t=>pb.α (η t)) γ (fun t=>s (η t)) (fun t=>w (η t)) (fun t=>u (η t)) lam mu
    (fun t=>pa.major (η t)) (fun t=>pb.major (η t)) K (-(a/b)) (-(dot pa.val pb.val)) K0 qpos
    (fun t=>wp _) (fun t=>up _) (fun t=>(mix t).1) (fun t=>(mix t).2.1)
    (fun t=>pa.ap _) (fun t=>pb.ap _) (fun t i=>(cmpA t i).1) (fun t i=>(cmpB t i).1)
    (fun t=>pa.am _) (fun t=>pb.am _) (fun t i=>(cmpA t i).2) (fun t i=>(cmpB t i).2)
    (fun t=>pa.major0 _) (fun t=>pb.major0 _) (fun t=>pa.majorN _) (fun t=>pb.majorN _)
    (fun t i j ne=>cap _ _ _ (ag i) (ag j) (fun h=>ne (ia h)))
    (fun t i j ne=>cap _ _ _ (bg i) (bg j) (fun h=>ne (ib h)))
    (fun t i j=>cap _ _ _ (ag i) (bg j) (Ne.symm (ba j i)))
    (LL _ _ pa.majorL) (LL _ _ pb.majorL) (fun i=>LL _ _ (PA.2.2.2.1 i)) (fun i=>LL _ _ (PB.2.2.2.1 i)) ratio
    (LL _ _ deficit)
  have Ueq t : coordinates (fun i=>Z (η t) (Aall i)) (wt t)=
      (fun j=>coordinates (fun i=>Z (η t) (A i)) (θ t) j+coordinates (fun i=>Z (η t) (B i)) (γ t) j) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=2)]
    simp only [wt,Aall,Fin.addCases_left,Fin.addCases_right]
  have roweq t : (fun i=>Z (η t) (Aall i))=Fin.addCases (motive:=fun _=>Fin (n+7)→R)
      (fun i=>Z (η t) (A i)) (fun i=>Z (η t) (B i)) := by
    funext i
    refine Fin.addCases (motive:=fun i=>Z (η t) (Aall i)=Fin.addCases (motive:=fun _=>Fin (n+7)→R)
      (fun i=>Z (η t) (A i)) (fun i=>Z (η t) (B i)) i) ?_ ?_ i
    · intro i;simp only [Aall,Fin.addCases_left]
    · intro i;simp only [Aall,Fin.addCases_right]
  have Wp t i : 0<wt t i :=
    Fin.addCases (m:=2) (n:=2) (motive:=fun i=>0<wt t i) (fun a=>by simpa only [wt,Fin.addCases_left] using (cmpA t a).1)
      (fun b=>by simpa only [wt,Fin.addCases_right] using (cmpB t b).1) i
  have Wm t : finSum (wt t)=1 := by
    rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=2)]
    simp only [wt,Fin.addCases_left,Fin.addCases_right,(mass t).1,(mass t).2,(mix t).2.2]
  have ag' i : good (Aall i) :=
    Fin.addCases (m:=2) (n:=2) (motive:=fun i=>good (Aall i)) (fun i=>by simpa only [Aall,Fin.addCases_left] using ag i)
      (fun i=>by simpa only [Aall,Fin.addCases_right] using bg i) i
  have dis D (da : ∀ i,D≠A i) (db : ∀ i,D≠B i) j : D≠Aall j :=
    Fin.addCases (m:=2) (n:=2) (motive:=fun j=>D≠Aall j) (fun j=>by simpa only [Aall,Fin.addCases_left] using da j)
      (fun j=>by simpa only [Aall,Fin.addCases_right] using db j) j
  have span' y W0 (H : ∀ i,dot (E i) y=0) := span y W0 (H 0) (H 1) (H 2)
  have Czero i j : RealConverges (fun t=>orthogonalResidual (fun u=>W t ((pc i).p u)) ((pc i).h t)
        (coordinates (fun j=>Z t (C i j)) ((pc i).α t)) j) 0 := by
    have H := recovery_limit_when_weight_positive _ _ _ _ (wc i) (pc i).weightL ((pc i).valL j)
    simpa only [id,vc,show (0:R)/(pc i).weight=0 by grind only] using H
  obtain ⟨σ,ss,out⟩ := antipodal_family_with_zero_merge_target_edges_universalResidual (fun t=>W (η t)) W0
    (fun i j=>LL _ _ (WL i j)) (fun t=>Z (η t)) o good (fun t=>s (η t)) K H Q S G (fun t=>sp _) Fη
    Aall ag' AB wt Wp Wm (fun i j=>by simpa only [roweq] using rate i j) E C cg (fun i j=>dis _ (CA i j) (CB i j)) CD
    v ω cz l lp lz span' pcη (fun i j=>LL _ _ (Czero i j)) F fg (fun i=>dis _ (fa i) (fb i)) fc
    (fun i j=>LL _ _ (F0 i j))
    (fun t i=>by simpa only [Ueq] using bal t i) (fun D h=>LL _ _ (invL D h)) (fun D h j=>LL _ _ (vL D h j))
  exact ⟨(fun t=>η (σ t)),strict_steps_compose_sequences η σ es ss,(fun t=>wt (σ t)),
    (fun t i=>le_of_lt (Wp _ _)),(fun t=>Wm _),out⟩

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
