import AWGNOppositeProjectionPreparation
import AWGNThreeSimplexOneGuardConvexBalance
import AWGNFourBlockEntryRateAssembly
import AWGNDualCenteredPhysicalSimplexMergeFive
import AWGNThreeBlockRelativeRatioLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 47000000 in
theorem three_simplex_one_guard_physical_ready {m n a b c d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (B : Fin (b+1)→CentroidBlock m) (C : Fin (c+1)→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (cg : ∀ i,good (C i))
    (ai : Function.Injective A) (bi : Function.Injective B) (ci : Function.Injective C)
    (ba : ∀ i j,B i≠A j) (ca : ∀ i j,C i≠A j) (cb : ∀ i j,C i≠B j)
    (D : CentroidBlock m) (dg : good D)
    (da : ∀ i,D≠A i) (db : ∀ i,D≠B i) (dc : ∀ i,D≠C i)
    (v : CentroidBlock m→Fin d→R)
    (pa : SimplexCompactCovering W W0 Z o good A s K S v id)
    (pb : SimplexCompactCovering W W0 Z o good B s K S v id)
    (pc : SimplexCompactCovering W W0 Z o good C s K S v id)
    (RA : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G frame v pa)
    (RB : CenteredSimplexPhysicalRates W W0 Z o good B s K H Q S G frame v pb)
    (RC : CenteredSimplexPhysicalRates W W0 Z o good C s K H Q S G frame v pc)
    (az : pa.weight=0) (bz : pb.weight=0) (cz : pc.weight=0)
    (r e h : R) (rp : 0<r) (ep : 0<e) (hp : 0<h)
    (di0 : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) 0)
    (diL : ∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (anti : ∀ j,pa.val j+r*pb.val j+e*pc.val j+h*v D j=0) :
    let E : Fin (((((a+b)+c)+1)+1)+1)→Fin d→R := Fin.cases pb.val
      (Fin.cases pc.val (Fin.cases (v D) (entryJoin3 (fun i : Fin a=>v (A i.succ)) (fun i : Fin b=>v (B i.succ)) (fun i : Fin c=>v (C i.succ)))))
    CoordinateIndependent E →
    let sites := Fin.addCases (motive:=fun _=>CentroidBlock m) (entryJoin3 A B C) (fun _ : Fin 1=>D)
    ∃ J : Nat,∃ γ : Nat→Fin ((((a+1)+(b+1))+(c+1))+1)→R,
      (∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*zeroSelfDeficit (fun l=>Z (t+J) (sites l)) K i j*
        γ t j/γ t i) 0) ∧
      ∀ t i,dot (E i) (orthogonalResidual (W (t+J)) (frame.2.2.2.2.2.2.2.1 (t+J))
        (coordinates (fun j=>Z (t+J) (sites j)) (γ t)))=0 := by
  intro E EI sites
  let Z_A := fun t i=>Z t (A i)
  let Z_B := fun t i=>Z t (B i)
  let Z_D := fun t i=>Z t (C i)
  let IA := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z_A t i) 0
  let IB := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z_B t i) 0
  let IC := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z_D t i) 0
  let hw := frame.2.2.2.2.2.2.2.1
  let A₂ := fun t i=>orthogonalResidual (W t) (hw t) (Z_A t i)
  let B₂ := fun t i=>orthogonalResidual (W t) (hw t) (Z_B t i)
  let C₂ := fun t i=>orthogonalResidual (W t) (hw t) (Z_D t i)
  let α := pa.α
  let β := pb.α
  let δ := pc.α
  let w := RA.w
  let u := RB.w
  let P_A := fun t=>orthogonalResidual (fun j=>W t (pa.p j)) (pa.h t) (coordinates (Z_A t) (α t))
  let P_B := fun t=>orthogonalResidual (fun j=>W t (pb.p j)) (pb.h t) (coordinates (Z_B t) (β t))
  let P_C := fun t=>orthogonalResidual (fun j=>W t (pc.p j)) (pc.h t) (coordinates (Z_D t) (δ t))
  let inv := RC.w
  let Z_G := fun t (_ : Fin 1)=>Z t D
  let vg := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
  let G₂ := fun t=>orthogonalResidual (W t) (hw t) (Z t D)
  have gp t : 0<vg t := compact_weight_positive _ _
  have GL := (physical_union_normalized_limits W W0 WL Z o good s K H Q S G frame pa.p id
    (fun i j h=>h) (fun i=>⟨pa.p i,rfl⟩) pa.h hw (fun t=>coordinates (Z_A t) (α t)) w pa.val pa.Wval
    RA.ownMacroL).2 D dg (v D) diL
  obtain ⟨J,θ,χ,η,lam,mu,nu,xi,shares,rAB,rAD,rAG,ms,boxA,boxB,boxC,probe⟩ :=
    three_simplex_one_guard_convex_balance A₂ B₂ α IA β IB pa.ap pb.ap pa.am pb.am
      w u RA.wp RB.wp (fun i=>v (A i)) (fun i=>v (B i)) C₂ δ IC inv RC.wp pc.ap pc.am (fun i=>v (C i))
      pa.val pb.val pc.val r e rp ep G₂ vg gp (v D) h hp GL RC.macroL RC.coarse RC.fine RC.rawScaledL anti EI
      RA.coarse RB.coarse RA.fine RB.fine RA.rawScaledL RB.rawScaledL RA.macroL RB.macroL
  let S := fun t=>s (t+J)
  let WL' := fun (Y : Nat→R) (h : R) (L : RealConverges Y h)=>convergence_after_common_tail Y h L J
  let GZ := fun t=>Z_G (t+J)
  let βG : Nat→Fin 1→R := fun t _=>xi t
  let one : Nat→Fin 1→R := fun _ _=>1
  let LG := fun t=>centroidRawProfile (Z t D)
  have oneM t : finSum (one t)=1 := by
    simp only [one,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have single (Y0 : Fin d→R) : coordinates (fun _ : Fin 1=>Y0) (fun _=>1)=Y0 := by
    funext j
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
      AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul]
  let AZ := fun t=>Z_A (t+J)
  let BZ := fun t=>Z_B (t+J)
  let DZ := fun t=>Z_D (t+J)
  let az' := fun t=>α (t+J)
  let bz' := fun t=>β (t+J)
  let dwt := η
  let dz' := fun t=>δ (t+J)
  have cap := frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have relAB := covering_simplex_relative_cross pa pb bg ba frame.2.1
  have relAD := covering_simplex_relative_cross pa pc cg ca frame.2.1
  have relBD := covering_simplex_relative_cross pb pc cg cb frame.2.1
  have w0 : RealConverges w 0 := by simpa only [az] using RA.wl
  have u0 : RealConverges u 0 := by simpa only [bz] using RB.wl
  have dAB := nested_fine_macro_deficit_limit _ _ P_A P_B w u K pa.val pb.val
    (fun t=>le_of_lt (RA.wp t)) (fun t=>le_of_lt (RB.wp t)) w0 u0 RA.ownMacroL RB.ownMacroL relAB
  have inv0 : RealConverges inv 0 := cz ▸ RC.wl
  have dAD := nested_fine_macro_deficit_limit _ _ P_A P_C w inv K pa.val pc.val
    (fun t=>le_of_lt (RA.wp t)) (fun t=>le_of_lt (RC.wp t)) w0 inv0 RA.ownMacroL RC.ownMacroL relAD
  have dBD := nested_fine_macro_deficit_limit _ _ P_B P_C u inv K pb.val pc.val
    (fun t=>le_of_lt (RB.wp t)) (fun t=>le_of_lt (RC.wp t)) u0 inv0 RB.ownMacroL RC.ownMacroL relBD
  have capA t i j (ne : i≠j) := cap t _ _ (ag i) (ag j) (fun h=>ne (ai h))
  have capB t i j (ne : i≠j) := cap t _ _ (bg i) (bg j) (fun h=>ne (bi h))
  have capD t i j (ne : i≠j) := cap t _ _ (cg i) (cg j) (fun h=>ne (ci h))
  have capG t (i j : Fin 1) (ne : i≠j) : dot (Z_G t i) (Z_G t j)≤K := False.elim (ne (Subsingleton.elim i j))
  have singleWeight t : vg t*LG t=1 := compact_weight_profile_mass _ _
  have vgRoom : RealConverges (fun t=>s t/vg t) 0 := by
    have E t : s t/vg t=s t*LG t := by
      have C := AwgnFieldToolkit.div_mul_cancel (a:=s t) (show vg t≠0 by have H:=gp t;grind only)
      have V := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show vg t≠0 by have H:=gp t;grind only)
      have X := singleWeight t
      grind only
    simpa only [E] using frame.1 _ dg
  have LG0 t : 0≤LG t := by
    have H : 1≤LG t := site_profile_ge_one (fun _ : Fin 1=>Z t D) 0
    grind only
  have gMajor t i : centroidRawProfile (GZ t i)≤LG (t+J)*one t i := by
    have eq : centroidRawProfile (GZ t i)=LG (t+J)*one t i := by
      change LG (t+J)=LG (t+J)*1
      grind only
    rw [eq]
    exact AwgnFieldToolkit.le_refl
  have gShrink : RealConverges (fun t=>S t*S t*LG (t+J)*finSum
      (fun j=>one t j*centroidRawProfile (GZ t j))) 0 := by
    have Y := WL' _ _ (frame.1 _ dg)
    have H := limit_mul _ _ _ _ Y Y
    have Eq t : S t*S t*LG (t+J)*finSum (fun j=>one t j*centroidRawProfile (GZ t j))=
         (s (t+J)*LG (t+J))*(s (t+J)*LG (t+J)) := by
      simp only [one,GZ,Z_G,S,LG,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
        AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul]
      grind only
    simpa only [Eq,AwgnFieldToolkit.zero_mul] using H
  have gRoom i : RealConverges (fun t=>S t/(vg (t+J)*one t i)) 0 := by
    simpa only [S,one,Lean.Grind.Semiring.mul_one] using WL' _ _ vgRoom
  have gpos t i : 0<βG t i := (shares t).2.2.2.1
  have gBox t i : xi t*one t i≤2*βG t i ∧ βG t i≤2*(xi t*one t i) := by
    have P := gpos t i
    change xi t*1≤2*xi t ∧ xi t≤2*(xi t*1)
    grind only
  have rBD := ratio_limit_of_two_relative_limits (fun t=>w (t+J)) (fun t=>u (t+J)) (fun t=>inv (t+J))
    lam mu nu (fun t=>RA.wp _) (fun t=>RB.wp _) (fun t=>RC.wp _) (fun t=>(shares t).1) (fun t=>(shares t).2.1)
    r e rp rAB rAD
  have cBD := (dual_positive_quantities_nonzero _ _ ep rp).2.2.2
  have abR := balanced_pair_merge_entry_rates AZ BZ az' θ bz' χ S (fun t=>w (t+J)) (fun t=>u (t+J)) lam mu
    (fun t=>pa.major (t+J)) (fun t=>pb.major (t+J)) K r (-(dot pa.val pb.val)) K0 rp
    (fun _=>RA.wp _) (fun _=>RB.wp _) (fun t=>(shares t).1) (fun t=>(shares t).2.1)
    (fun _=>pa.ap _) (fun _=>pb.ap _) (fun t i=>(boxA t i).1) (fun t i=>(boxB t i).1)
    (fun _=>pa.am _) (fun _=>pb.am _) (fun t i=>(boxA t i).2) (fun t i=>(boxB t i).2)
    (fun _=>pa.major0 _) (fun _=>pb.major0 _) (fun _=>pa.majorN _) (fun _=>pb.majorN _)
    (fun _=>capA _) (fun _=>capB _) (fun t i j=>cap _ _ _ (ag i) (bg j) (Ne.symm (ba j i)))
    (WL' _ _ pa.majorL) (WL' _ _ pb.majorL) (fun i=>WL' _ _ (RA.scaleRoom i)) (fun i=>WL' _ _ (RB.scaleRoom i))
    rAB (WL' _ _ dAB)
  have adR := balanced_pair_merge_entry_rates AZ DZ az' θ dz' dwt S (fun t=>w (t+J)) (fun t=>inv (t+J)) lam nu
    (fun t=>pa.major (t+J)) (fun t=>pc.major (t+J)) K e (-(dot pa.val pc.val)) K0 ep
    (fun _=>RA.wp _) (fun _=>RC.wp _) (fun t=>(shares t).1) (fun t=>(shares t).2.2.1)
    (fun _=>pa.ap _) (fun _=>pc.ap _) (fun t i=>(boxA t i).1) (fun t i=>(boxC t i).1)
    (fun _=>pa.am _) (fun _=>pc.am _) (fun t i=>(boxA t i).2) (fun t i=>(boxC t i).2)
    (fun _=>pa.major0 _) (fun _=>pc.major0 _) (fun _=>pa.majorN _) (fun _=>pc.majorN _)
    (fun _=>capA _) (fun _=>capD _) (fun t i j=>cap _ _ _ (ag i) (cg j) (Ne.symm (ca j i)))
    (WL' _ _ pa.majorL) (WL' _ _ pc.majorL) (fun i=>WL' _ _ (RA.scaleRoom i)) (fun i=>WL' _ _ (RC.scaleRoom i))
    rAD (WL' _ _ dAD)
  have bdR := balanced_pair_merge_entry_rates BZ DZ bz' χ dz' dwt S (fun t=>u (t+J)) (fun t=>inv (t+J)) mu nu
    (fun t=>pb.major (t+J)) (fun t=>pc.major (t+J)) K (e/r) (-(dot pb.val pc.val)) K0 cBD
    (fun _=>RB.wp _) (fun _=>RC.wp _) (fun t=>(shares t).2.1) (fun t=>(shares t).2.2.1)
    (fun _=>pb.ap _) (fun _=>pc.ap _) (fun t i=>(boxB t i).1) (fun t i=>(boxC t i).1)
    (fun _=>pb.am _) (fun _=>pc.am _) (fun t i=>(boxB t i).2) (fun t i=>(boxC t i).2)
    (fun _=>pb.major0 _) (fun _=>pc.major0 _) (fun _=>pb.majorN _) (fun _=>pc.majorN _)
    (fun _=>capB _) (fun _=>capD _) (fun t i j=>cap _ _ _ (bg i) (cg j) (Ne.symm (cb j i)))
    (WL' _ _ pb.majorL) (WL' _ _ pc.majorL) (fun i=>WL' _ _ (RB.scaleRoom i)) (fun i=>WL' _ _ (RC.scaleRoom i))
    rBD (WL' _ _ dBD)
  have rBG := ratio_limit_of_two_relative_limits (fun t=>w (t+J)) (fun t=>u (t+J)) (fun t=>vg (t+J))
    lam mu xi (fun t=>RA.wp _) (fun t=>RB.wp _) (fun t=>gp _) (fun t=>(shares t).1) (fun t=>(shares t).2.1)
    r h rp rAB rAG
  have rCG := ratio_limit_of_two_relative_limits (fun t=>w (t+J)) (fun t=>inv (t+J)) (fun t=>vg (t+J))
    lam nu xi (fun t=>RA.wp _) (fun t=>RC.wp _) (fun t=>gp _) (fun t=>(shares t).1) (fun t=>(shares t).2.2.1)
    e h ep rAD rAG
  have posBG := (dual_positive_quantities_nonzero _ _ hp rp).2.2.2
  have posCG := (dual_positive_quantities_nonzero _ _ hp ep).2.2.2
  have dAG := nested_fine_macro_deficit_limit _ _ P_A (fun t=>Z t D) w vg K pa.val (v D)
    (fun t=>le_of_lt (RA.wp t)) (fun t=>le_of_lt (gp t)) w0 di0 RA.ownMacroL diL
    (covering_simplex_external_relative pa D dg da)
  have AGR := balanced_pair_merge_entry_rates AZ GZ az' θ one βG S (fun t=>w (t+J)) (fun t=>vg (t+J)) lam xi
    (fun t=>pa.major (t+J)) (fun t=>LG (t+J)) K h (-(dot pa.val (v D))) K0 hp
    (fun _=>RA.wp _) (fun _=>gp _) (fun t=>(shares t).1) (fun t=>(shares t).2.2.2.1)
    (fun _=>pa.ap _) (fun _ _=>by change 0<(1:R);grind only) (fun t i=>(boxA t i).1) gpos
    (fun _=>pa.am _) oneM (fun t i=>(boxA t i).2) gBox
    (fun _=>pa.major0 _) (fun _=>LG0 _) (fun _=>pa.majorN _) gMajor
    (fun _=>capA _) (fun _=>capG _) (fun t i _=>cap _ _ _ (ag i) dg (Ne.symm (da i)))
    (WL' _ _ pa.majorL) gShrink (fun i=>WL' _ _ (RA.scaleRoom i)) gRoom rAG
    (by simpa only [GZ,Z_G,one,single,id,AZ,Z_A,az',α] using WL' _ _ dAG)
  have dBG := nested_fine_macro_deficit_limit _ _ P_B (fun t=>Z t D) u vg K pb.val (v D)
    (fun t=>le_of_lt (RB.wp t)) (fun t=>le_of_lt (gp t)) u0 di0 RB.ownMacroL diL
    (covering_simplex_external_relative pb D dg db)
  have BGR := balanced_pair_merge_entry_rates BZ GZ bz' χ one βG S (fun t=>u (t+J)) (fun t=>vg (t+J)) mu xi
    (fun t=>pb.major (t+J)) (fun t=>LG (t+J)) K (h/r) (-(dot pb.val (v D))) K0 posBG
    (fun _=>RB.wp _) (fun _=>gp _) (fun t=>(shares t).2.1) (fun t=>(shares t).2.2.2.1)
    (fun _=>pb.ap _) (fun _ _=>by change 0<(1:R);grind only) (fun t i=>(boxB t i).1) gpos
    (fun _=>pb.am _) oneM (fun t i=>(boxB t i).2) gBox
    (fun _=>pb.major0 _) (fun _=>LG0 _) (fun _=>pb.majorN _) gMajor
    (fun _=>capB _) (fun _=>capG _) (fun t i _=>cap _ _ _ (bg i) dg (Ne.symm (db i)))
    (WL' _ _ pb.majorL) gShrink (fun i=>WL' _ _ (RB.scaleRoom i)) gRoom rBG
    (by simpa only [GZ,Z_G,one,single,id,BZ,Z_B,bz',β] using WL' _ _ dBG)
  have dCG := nested_fine_macro_deficit_limit _ _ P_C (fun t=>Z t D) inv vg K pc.val (v D)
    (fun t=>le_of_lt (RC.wp t)) (fun t=>le_of_lt (gp t)) inv0 di0 RC.ownMacroL diL
    (covering_simplex_external_relative pc D dg dc)
  have CGR := balanced_pair_merge_entry_rates DZ GZ dz' dwt one βG S (fun t=>inv (t+J)) (fun t=>vg (t+J)) nu xi
    (fun t=>pc.major (t+J)) (fun t=>LG (t+J)) K (h/e) (-(dot pc.val (v D))) K0 posCG
    (fun _=>RC.wp _) (fun _=>gp _) (fun t=>(shares t).2.2.1) (fun t=>(shares t).2.2.2.1)
    (fun _=>pc.ap _) (fun _ _=>by change 0<(1:R);grind only) (fun t i=>(boxC t i).1) gpos
    (fun _=>pc.am _) oneM (fun t i=>(boxC t i).2) gBox
    (fun _=>pc.major0 _) (fun _=>LG0 _) (fun _=>pc.majorN _) gMajor
    (fun _=>capD _) (fun _=>capG _) (fun t i _=>cap _ _ _ (cg i) dg (Ne.symm (dc i)))
    (WL' _ _ pc.majorL) gShrink (fun i=>WL' _ _ (RC.scaleRoom i)) gRoom rCG
    (by simpa only [GZ,Z_G,one,single,id,DZ,Z_D,dz',δ] using WL' _ _ dCG)
  let zz := fun t=>entryJoin3 (θ t) (χ t) (dwt t)
  have rates := four_block_entry_rates_from_pairwise S K AZ BZ DZ GZ θ χ dwt βG abR adR bdR AGR BGR CGR
  have wpos t i : 0<zz t i := by
    refine Fin.addCases (m:=((a+1)+(b+1))) (n:=c+1) (motive:=fun i=>0<zz t i) ?_ ?_ i
    · intro j
      refine Fin.addCases (m:=a+1) (n:=b+1) (motive:=fun j=>0<zz t (Fin.castAdd (c+1) j)) ?_ ?_ j
      · intro j;simpa only [zz,entryJoin3_left] using (boxA t j).1
      · intro j;simpa only [zz,entryJoin3_middle] using (boxB t j).1
    · intro j;simpa only [zz,entryJoin3_right] using (boxC t j).1
  have splitMass t : finSum (zz t)=lam t+mu t+nu t := by
    unfold zz entryJoin3
    rw [AwgnFieldProjection.finSum_partition (m:=((a+1)+(b+1))) (k:=c+1),
        AwgnFieldProjection.finSum_partition (m:=a+1) (k:=b+1)]
    simp only [Fin.addCases_left,Fin.addCases_right]
    change finSum (θ t)+finSum (χ t)+finSum (dwt t)=_
    rw [(ms t).1,(ms t).2.1,(ms t).2.2]
  let z := fun t=>Fin.addCases (motive:=fun _=>R) (zz t) (βG t)
  have zp t i : 0<z t i := Fin.addCases (motive:=fun i=>0<z t i)
    (fun i=>by simpa only [z,Fin.addCases_left] using wpos t i)
    (fun i=>by simpa only [z,Fin.addCases_right] using gpos t i) i
  have wmass t : finSum (z t)=1 := by
    unfold z
    rw [AwgnFieldProjection.finSum_partition (k:=1)]
    simp only [Fin.addCases_left,Fin.addCases_right]
    have h : finSum (βG t)=xi t := by
      simp only [βG,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    rw [splitMass,h]
    exact (shares t).2.2.2.2
  have zl t : (fun i=>Z (t+J) (sites i))=
      Fin.addCases (motive:=fun _=>Fin d→R) (entryJoin3 (AZ t) (BZ t) (DZ t)) (GZ t) := by
    funext i
    refine Fin.addCases (motive:=fun i=>Z (t+J) (sites i)=_) ?_ ?_ i
    · intro i
      simp only [sites,Fin.addCases_left]
      refine Fin.addCases (m:=((a+1)+(b+1))) (n:=c+1)
        (motive:=fun i=>Z (t+J) (entryJoin3 A B C i)=entryJoin3 (AZ t) (BZ t) (DZ t) i) ?_ ?_ i
      · intro j
        refine Fin.addCases (m:=a+1) (n:=b+1) (motive:=fun j=>Z (t+J) (entryJoin3 A B C (Fin.castAdd (c+1) j))=
          entryJoin3 (AZ t) (BZ t) (DZ t) (Fin.castAdd (c+1) j)) ?_ ?_ j
        · intro j;simp only [entryJoin3_left];rfl
        · intro j;simp only [entryJoin3_middle];rfl
      · intro j;simp only [entryJoin3_right];rfl
    · intro j;simp only [sites,Fin.addCases_right,GZ,Z_G]
  refine ⟨J,z,zp,wmass,fun i j=>by simpa only [zl,z,zz] using rates i j,?_⟩
  intro t i
  have Eqt : coordinates (fun j=>Z (t+J) (sites j)) (z t)=
    (fun j=>coordinates (AZ t) (θ t) j+coordinates (BZ t) (χ t) j+coordinates (DZ t) (dwt t) j+xi t*Z (t+J) D j) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_partition (k:=1),
      AwgnFieldProjection.finSum_partition (m:=((a+1)+(b+1))) (k:=c+1),
      AwgnFieldProjection.finSum_partition (m:=a+1) (k:=b+1)]
    simp only [sites,z,zz,Fin.addCases_left,Fin.addCases_right,entryJoin3_left,entryJoin3_middle,entryJoin3_right,
      AZ,BZ,DZ,Z_A,Z_B,Z_D,βG,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  rw [Eqt,orthogonal_residual_add_vectors,orthogonal_residual_add_vectors,orthogonal_residual_add_vectors,
    weighted_projection_residual_commute,weighted_projection_residual_commute,weighted_projection_residual_commute,
    fixed_frame_residual_scale]
  exact probe t i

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
