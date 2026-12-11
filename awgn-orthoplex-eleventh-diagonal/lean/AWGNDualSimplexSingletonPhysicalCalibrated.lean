import AWGNDualSimplexSingletonConvexBalanceWithScale
import AWGNRecycledCalibrationRoom
import AWGNFourCoefficientSupport
import AWGNDualCenteredPhysicalSimplexMergeFive
import AWGNThreeBlockRelativeRatioLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos)
open AwgnBisection (StrictSteps)

private theorem macro_basis_entry_bound (u b g m a B : R)
    (hu : 0<u) (hb : 0<b) (hg : 0<g) (hm : 0<m) (ha : 0<a)
    (cmp : m*b≤2*a) (bnd : 1/(g*m/u)≤B) :
    realAbs (u*b/(g*a))≤2*B := by
  have PG := AwgnFieldToolkit.mul_pos hg ha
  have Z := (dual_positive_quantities_nonzero _ _ (AwgnFieldToolkit.mul_pos hg hm) hu).2.2.2
  have I := inverse_positive_of_positive _ Z
  have R1 := AwgnFieldToolkit.div_mul_cancel (a:=g*m) (show u≠0 by grind only)
  have R2 := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show g*m/u≠0 by grind only)
  have UU : (g*m)*(1/(g*m/u))=u := by
    have H := congrArg (fun z:R=>z*(1/(g*m/u))) R1
    grind only
  have r := AwgnFieldToolkit.mul_le_mul_of_nonneg_left cmp (le_of_lt hg)
  have s := AwgnFieldToolkit.mul_le_mul_of_nonneg_right r (le_of_lt I)
  have h : u*b≤(2*(g*a))*(1/(g*m/u)) := by
    have L : (g*(m*b))*(1/(g*m/u))=u*b := by grind only
    rw [L] at s
    have E : g*(2*a)=2*(g*a) := by grind only
    rwa [E] at s
  have U := AwgnFieldToolkit.mul_le_mul_of_nonneg_left bnd (le_of_lt (AwgnFieldToolkit.mul_pos (show (0:R)<2 by grind only) PG))
  have H := AwgnFieldToolkit.le_trans h U
  have T := AwgnFieldToolkit.div_mul_cancel (a:=u*b) (show g*a≠0 by grind only)
  have P := (dual_positive_quantities_nonzero _ _ (AwgnFieldToolkit.mul_pos hu hb) PG).2.2.2
  unfold realAbs
  split <;> try grind only
  apply positive_scale_le_cancel PG
  calc
    (g*a)*(u*b/(g*a)) = u*b := by grind only
    _ ≤ (2*(g*a))*B := H
    _ = (g*a)*(2*B) := by grind only


set_option maxHeartbeats 41000000 in
theorem dual_simplex_singleton_physical_calibrated {m n a b d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G) (sp : ∀ t,0<s t)
    (A : Fin (a+1)→CentroidBlock m) (B : Fin (b+1)→CentroidBlock m) (D : CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (dg : good D)
    (ai : Function.Injective A) (bi : Function.Injective B)
    (ba : ∀ i j,B i≠A j) (da : ∀ i,D≠A i) (db : ∀ i,D≠B i)
    (v : CentroidBlock m→Fin d→R)
    (pa : SimplexCompactCovering W W0 Z o good A s K S v id)
    (pb : SimplexCompactCovering W W0 Z o good B s K S v id)
    (RA : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G frame v pa)
    (RB : CenteredSimplexPhysicalRates W W0 Z o good B s K H Q S G frame v pb)
    (az : pa.weight=0) (bz : pb.weight=0)
    (c e : R) (cp : 0<c) (ep : 0<e)
    (anti : ∀ j,pa.val j+c*pb.val j+e*v D j=0) :
    let E : Fin (((a+b)+1)+1)→Fin d→R := Fin.cases pb.val
      (Fin.cases (v D) (Fin.addCases (fun i : Fin a=>v (A i.succ)) (fun i : Fin b=>v (B i.succ))))
    CoordinateIndependent E →
    let inv := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    RealConverges inv 0 →
    (∀ j,RealConverges (fun t=>inv t*Z t D j) (v D j)) →
    let sites := entryJoin3 A B (fun _ : Fin 1=>D)
    ∃ J : Nat,∃ γ : Nat→Fin (((a+1)+(b+1))+1)→R,
      (∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*zeroSelfDeficit (fun l=>Z (t+J) (sites l)) K i j*
        γ t j/γ t i) 0) ∧
      (∀ t i,dot (E i) (orthogonalResidual (W (t+J)) (frame.2.2.2.2.2.2.2.1 (t+J))
        (coordinates (fun j=>Z (t+J) (sites j)) (γ t)))=0) ∧
      ∃ g : Nat→R,∃ Cal : Nat→Fin (((a+b)+1)+1)→Fin (((a+1)+(b+1))+1)→R,
        (∀ t,0<g t) ∧
        (∀ j,RealConverges (fun t=>g t*orthogonalResidual (W (t+J)) (frame.2.2.2.2.2.2.2.1 (t+J))
          (coordinates (fun i=>Z (t+J) (sites i)) (γ t)) j) 0) ∧
        (∀ i,RealConverges (fun t=>s (t+J)/(g t*γ t i)) 0) ∧
        (∀ i j,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (Cal t i j/(g t*γ t j))≤M) ∧
        ∀ i j,RealConverges (fun t=>coordinates
          (fun l=>orthogonalResidual (W (t+J)) (frame.2.2.2.2.2.2.2.1 (t+J)) (Z (t+J) (sites l))) (Cal t i) j) (E i j) := by
  intro E EI inv iL diL sites
  let Z_A := fun t i=>Z t (A i)
  let Z_B := fun t i=>Z t (B i)
  let Z_D := fun t (_ : Fin 1)=>Z t D
  let IA := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z_A t i) 0
  let IB := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z_B t i) 0
  let hw := frame.2.2.2.2.2.2.2.1
  let A₂ := fun t i=>orthogonalResidual (W t) (hw t) (Z_A t i)
  let B₂ := fun t i=>orthogonalResidual (W t) (hw t) (Z_B t i)
  let Y := fun t=>orthogonalResidual (W t) (hw t) (Z t D)
  let α := pa.α
  let β := pb.α
  let w := RA.w
  let u := RB.w
  let P_A := fun t=>orthogonalResidual (fun j=>W t (pa.p j)) (pa.h t) (coordinates (Z_A t) (α t))
  let P_B := fun t=>orthogonalResidual (fun j=>W t (pb.p j)) (pb.h t) (coordinates (Z_B t) (β t))
  have ip t : 0<inv t := compact_weight_positive _ _
  have YL := (physical_union_normalized_limits W W0 WL Z o good s K H Q S G frame pa.p id
    (fun i j h=>h) (fun i=>⟨pa.p i,rfl⟩) pa.h hw (fun t=>coordinates (Z_A t) (α t)) w pa.val pa.Wval
    RA.ownMacroL).2 D dg (v D) diL
  obtain ⟨J,θ,χ,lam,mu,nu,shares,rAB,rAD,ms,boxA,boxB,probe,scaled⟩ :=
    dual_simplex_singleton_convex_balance_with_scale A₂ B₂ α IA β IB pa.ap pb.ap pa.am pb.am
      w u RA.wp RB.wp (fun i=>v (A i)) (fun i=>v (B i)) Y inv ip pa.val pb.val (v D) c e cp ep YL anti EI
      RA.coarse RB.coarse RA.fine RB.fine RA.rawScaledL RB.rawScaledL RA.macroL RB.macroL
  let S := fun t=>s (t+J)
  let WL' := fun (Y : Nat→R) (h : R) (L : RealConverges Y h)=>convergence_after_common_tail Y h L J
  let AZ := fun t=>Z_A (t+J)
  let BZ := fun t=>Z_B (t+J)
  let DZ := fun t=>Z_D (t+J)
  let az' := fun t=>α (t+J)
  let bz' := fun t=>β (t+J)
  let one : Nat→Fin 1→R := fun _ _=>1
  let dwt : Nat→Fin 1→R := fun t _=>nu t
  let LD := fun t=>centroidRawProfile (Z t D)
  have oneM t : finSum (one t)=1 := by
    simp only [one,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have single (Y0 : Fin d→R) : coordinates (fun _ : Fin 1=>Y0) (fun _=>1)=Y0 := by
    funext j
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
      AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul]
  have cap := frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have relAB := covering_simplex_relative_cross pa pb bg ba frame.2.1
  have relAD := covering_simplex_external_relative pa D dg da
  have relBD := covering_simplex_external_relative pb D dg db
  have w0 : RealConverges w 0 := by simpa only [az] using RA.wl
  have u0 : RealConverges u 0 := by simpa only [bz] using RB.wl
  have dAB := nested_fine_macro_deficit_limit _ _ P_A P_B w u K pa.val pb.val
    (fun t=>le_of_lt (RA.wp t)) (fun t=>le_of_lt (RB.wp t)) w0 u0 RA.ownMacroL RB.ownMacroL relAB
  have dAD := nested_fine_macro_deficit_limit _ _ P_A (fun t=>Z t D) w inv K pa.val (v D)
    (fun t=>le_of_lt (RA.wp t)) (fun t=>le_of_lt (ip t)) w0 iL RA.ownMacroL diL relAD
  have dBD := nested_fine_macro_deficit_limit _ _ P_B (fun t=>Z t D) u inv K pb.val (v D)
    (fun t=>le_of_lt (RB.wp t)) (fun t=>le_of_lt (ip t)) u0 iL RB.ownMacroL diL relBD
  have capA t i j (ne : i≠j) := cap t _ _ (ag i) (ag j) (fun h=>ne (ai h))
  have capB t i j (ne : i≠j) := cap t _ _ (bg i) (bg j) (fun h=>ne (bi h))
  have capD t (i j : Fin 1) (ne : i≠j) : dot (Z_D t i) (Z_D t j)≤K := False.elim (ne (Subsingleton.elim i j))
  have singleWeight t : inv t*LD t=1 := compact_weight_profile_mass _ _
  have invRoom : RealConverges (fun t=>s t/inv t) 0 := by
    have E t : s t/inv t=s t*LD t := by
      have C := AwgnFieldToolkit.div_mul_cancel (a:=s t) (show inv t≠0 by have H:=ip t;grind only)
      have V := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show inv t≠0 by have H:=ip t;grind only)
      have X := singleWeight t
      grind only
    simpa only [E] using frame.1 _ dg
  have LD0 t : 0≤LD t := by
    have H : 1≤LD t := site_profile_ge_one (fun _ : Fin 1=>Z t D) 0
    grind only
  have dMajor t i : centroidRawProfile (DZ t i)≤LD (t+J)*one t i := by
    have eq : centroidRawProfile (DZ t i)=LD (t+J)*one t i := by
      change LD (t+J)=LD (t+J)*1
      grind only
    rw [eq]
    exact AwgnFieldToolkit.le_refl
  have dShrink : RealConverges (fun t=>S t*S t*LD (t+J)*finSum
      (fun j=>one t j*centroidRawProfile (DZ t j))) 0 := by
    have Y := WL' _ _ (frame.1 _ dg)
    have H := limit_mul _ _ _ _ Y Y
    have Eq t : S t*S t*LD (t+J)*finSum (fun j=>one t j*centroidRawProfile (DZ t j))=
         (s (t+J)*LD (t+J))*(s (t+J)*LD (t+J)) := by
      simp only [one,DZ,Z_D,S,LD,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
        AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul]
      grind only
    simpa only [Eq,AwgnFieldToolkit.zero_mul] using H
  have dRoom i : RealConverges (fun t=>S t/(inv (t+J)*one t i)) 0 := by
    simpa only [S,one,Lean.Grind.Semiring.mul_one] using WL' _ _ invRoom
  have dpos t i : 0<dwt t i := (shares t).2.2.1
  have b1 t i : nu t*one t i≤2*dwt t i ∧ dwt t i≤2*(nu t*one t i) := by
    have P := dpos t i
    change nu t*1≤2*nu t ∧ nu t≤2*(nu t*1)
    grind only
  have rBD := ratio_limit_of_two_relative_limits (fun t=>w (t+J)) (fun t=>u (t+J)) (fun t=>inv (t+J))
    lam mu nu (fun t=>RA.wp _) (fun t=>RB.wp _) (fun t=>ip _) (fun t=>(shares t).1) (fun t=>(shares t).2.1)
    c e cp rAB rAD
  have cBD := (dual_positive_quantities_nonzero _ _ ep cp).2.2.2
  have abR := balanced_pair_merge_entry_rates AZ BZ az' θ bz' χ S (fun t=>w (t+J)) (fun t=>u (t+J)) lam mu
    (fun t=>pa.major (t+J)) (fun t=>pb.major (t+J)) K c (-(dot pa.val pb.val)) K0 cp
    (fun _=>RA.wp _) (fun _=>RB.wp _) (fun t=>(shares t).1) (fun t=>(shares t).2.1)
    (fun _=>pa.ap _) (fun _=>pb.ap _) (fun t i=>(boxA t i).1) (fun t i=>(boxB t i).1)
    (fun _=>pa.am _) (fun _=>pb.am _) (fun t i=>(boxA t i).2) (fun t i=>(boxB t i).2)
    (fun _=>pa.major0 _) (fun _=>pb.major0 _) (fun _=>pa.majorN _) (fun _=>pb.majorN _)
    (fun _=>capA _) (fun _=>capB _) (fun t i j=>cap _ _ _ (ag i) (bg j) (Ne.symm (ba j i)))
    (WL' _ _ pa.majorL) (WL' _ _ pb.majorL) (fun i=>WL' _ _ (RA.scaleRoom i)) (fun i=>WL' _ _ (RB.scaleRoom i))
    rAB (WL' _ _ dAB)
  have adR := balanced_pair_merge_entry_rates AZ DZ az' θ one dwt S (fun t=>w (t+J)) (fun t=>inv (t+J)) lam nu
    (fun t=>pa.major (t+J)) (fun t=>LD (t+J)) K e (-(dot pa.val (v D))) K0 ep
    (fun _=>RA.wp _) (fun _=>ip _) (fun t=>(shares t).1) (fun t=>(shares t).2.2.1)
    (fun _=>pa.ap _) (fun _ _=>by change 0<(1:R);grind only) (fun t i=>(boxA t i).1) dpos
    (fun _=>pa.am _) oneM (fun t i=>(boxA t i).2) b1
    (fun _=>pa.major0 _) (fun _=>LD0 _) (fun _=>pa.majorN _) dMajor
    (fun _=>capA _) (fun _=>capD _) (fun t i _=>cap _ _ _ (ag i) dg (Ne.symm (da i)))
    (WL' _ _ pa.majorL) dShrink (fun i=>WL' _ _ (RA.scaleRoom i)) dRoom rAD
    (by simpa only [DZ,Z_D,one,single,id,AZ,Z_A,az',α] using WL' _ _ dAD)
  have bdR := balanced_pair_merge_entry_rates BZ DZ bz' χ one dwt S (fun t=>u (t+J)) (fun t=>inv (t+J)) mu nu
    (fun t=>pb.major (t+J)) (fun t=>LD (t+J)) K (e/c) (-(dot pb.val (v D))) K0 cBD
    (fun _=>RB.wp _) (fun _=>ip _) (fun t=>(shares t).2.1) (fun t=>(shares t).2.2.1)
    (fun _=>pb.ap _) (fun _ _=>by change 0<(1:R);grind only) (fun t i=>(boxB t i).1) dpos
    (fun _=>pb.am _) oneM (fun t i=>(boxB t i).2) b1
    (fun _=>pb.major0 _) (fun _=>LD0 _) (fun _=>pb.majorN _) dMajor
    (fun _=>capB _) (fun _=>capD _) (fun t i _=>cap _ _ _ (bg i) dg (Ne.symm (db i)))
    (WL' _ _ pb.majorL) dShrink (fun i=>WL' _ _ (RB.scaleRoom i)) dRoom rBD
    (by simpa only [DZ,Z_D,one,single,id,BZ,Z_B,bz',β] using WL' _ _ dBD)
  let z := fun t=>entryJoin3 (θ t) (χ t) (dwt t)
  have rates := three_block_entry_rates_from_pairwise S K AZ BZ DZ θ χ dwt abR adR bdR
  have wpos t i : 0<z t i := by
    refine Fin.addCases (m:=((a+1)+(b+1))) (n:=1) (motive:=fun i=>0<z t i) ?_ ?_ i
    · intro j
      refine Fin.addCases (m:=a+1) (n:=b+1) (motive:=fun j=>0<z t (Fin.castAdd 1 j)) ?_ ?_ j
      · intro j;simpa only [z,entryJoin3_left] using (boxA t j).1
      · intro j;simpa only [z,entryJoin3_middle] using (boxB t j).1
    · intro j;simpa only [z,entryJoin3_right] using dpos t j
  have wmass t : finSum (z t)=1 := by
    unfold z entryJoin3
    rw [AwgnFieldProjection.finSum_partition (m:=((a+1)+(b+1))) (k:=1),
        AwgnFieldProjection.finSum_partition (m:=a+1) (k:=b+1)]
    have H : finSum (dwt t)=nu t := by
      simp only [dwt,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    simp only [Fin.addCases_left,Fin.addCases_right]
    change finSum (θ t)+finSum (χ t)+finSum (dwt t)=1
    rw [(ms t).1,(ms t).2,H]
    exact (shares t).2.2.2
  have zl t : (fun i=>Z (t+J) (sites i))=entryJoin3 (AZ t) (BZ t) (DZ t) := by
    funext i
    refine Fin.addCases (m:=((a+1)+(b+1))) (n:=1)
      (motive:=fun i=>Z (t+J) (sites i)=entryJoin3 (AZ t) (BZ t) (DZ t) i) ?_ ?_ i
    · intro j
      refine Fin.addCases (m:=a+1) (n:=b+1) (motive:=fun j=>Z (t+J) (sites (Fin.castAdd 1 j))=
        entryJoin3 (AZ t) (BZ t) (DZ t) (Fin.castAdd 1 j)) ?_ ?_ j
      · intro j;simp only [sites,entryJoin3_left];rfl
      · intro j;simp only [sites,entryJoin3_middle];rfl
    · intro j;simp only [sites,entryJoin3_right];rfl
  have Eq t : coordinates (fun j=>Z (t+J) (sites j)) (z t)=
    (fun j=>coordinates (AZ t) (θ t) j+coordinates (BZ t) (χ t) j+nu t*Z (t+J) D j) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_partition (m:=((a+1)+(b+1))) (k:=1),
      AwgnFieldProjection.finSum_partition (m:=a+1) (k:=b+1)]
    simp only [sites,z,entryJoin3_left,entryJoin3_middle,entryJoin3_right,dwt,AZ,BZ,Z_A,Z_B,
      AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  let X := fun t l=>orthogonalResidual (W (t+J)) (hw (t+J)) (Z (t+J) (sites l))
  have RId t : orthogonalResidual (W (t+J)) (hw (t+J))
        (coordinates (fun i=>Z (t+J) (sites i)) (z t)) =
        (fun j=>coordinates (A₂ (t+J)) (θ t) j+coordinates (B₂ (t+J)) (χ t) j+nu t*Y (t+J) j) := by
    rw [Eq t,orthogonal_residual_add_vectors,orthogonal_residual_add_vectors,
      weighted_projection_residual_commute,weighted_projection_residual_commute,fixed_frame_residual_scale]
  let g t := w (t+J)/lam t
  have gp t : 0<g t := (dual_positive_quantities_nonzero _ _ (RA.wp _) (shares t).1).2.2.2
  have GL t : g t*lam t=w (t+J) :=
    AwgnFieldToolkit.div_mul_cancel (a:=w (t+J)) (show lam t≠0 by have H:=(shares t).1;grind only)
  have ratio_swap (z n : Nat→R) (c' : R)
      (H : RealConverges (fun t=>w (t+J)*(z t/lam t)/n t) c') :
      RealConverges (fun t=>g t*z t/n t) c' := by
    have E t : g t*z t/n t=w (t+J)*(z t/lam t)/n t := by
      congr 1
      have Q := AwgnFieldToolkit.div_mul_cancel (a:=z t) (show lam t≠0 by have H:=(shares t).1;grind only)
      have L := GL t
      have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show lam t≠0 by have H:=(shares t).1;grind only)
      have M : (g t*z t-w (t+J)*(z t/lam t))*lam t=0 := by grind only
      have V := congrArg (fun q:R=>q*(1/lam t)) M
      grind only
    simpa only [E] using H
  have GA : RealConverges (fun t=>g t*lam t/w (t+J)) 1 := by
    have E t : g t*lam t/w (t+J)=1 := by
      rw [GL]
      have D := AwgnFieldToolkit.div_mul_cancel (a:=w (t+J)) (show w (t+J)≠0 by have H:=RA.wp (t+J);grind only)
      have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show w (t+J)≠0 by have H:=RA.wp (t+J);grind only)
      have M : (w (t+J)/w (t+J)-1)*w (t+J)=0 := by grind only
      have V := congrArg (fun z:R=>z*(1/w (t+J))) M
      grind only
    simpa only [E] using limit_const 1
  have GB := ratio_swap mu (fun t=>u (t+J)) c rAB
  have GD := ratio_swap nu (fun t=>inv (t+J)) e rAD
  have sPos t : 0≤S t := by
    exact le_of_lt (sp (t+J))
  have shrinkA (X : Nat→R) (X0 : ∀ t,0≤X t) i
      (L : RealConverges (fun t=>X t/(w (t+J)*pa.α (t+J) i)) 0) :
      RealConverges (fun t=>X t/(g t*θ t i)) 0 :=
    recycled_calibration_scaled_room X g lam (fun t=>w (t+J)) (fun t=>pa.α (t+J) i) (fun t=>θ t i) 1 X0 gp
      (fun t=>(shares t).1) (fun t=>RA.wp _) (fun t=>pa.ap _ i) (fun t=>(boxA t i).1)
      (fun t=>(boxA t i).2.1) (by grind only) GA L
  have shrinkB (X : Nat→R) (X0 : ∀ t,0≤X t) i
      (L : RealConverges (fun t=>X t/(u (t+J)*pb.α (t+J) i)) 0) :
      RealConverges (fun t=>X t/(g t*χ t i)) 0 :=
    recycled_calibration_scaled_room X g mu (fun t=>u (t+J)) (fun t=>pb.α (t+J) i) (fun t=>χ t i) c X0 gp
      (fun t=>(shares t).2.1) (fun t=>RB.wp _) (fun t=>pb.ap _ i) (fun t=>(boxB t i).1)
      (fun t=>(boxB t i).2.1) cp GB L
  have sd : RealConverges (fun t=>S t/(g t*nu t)) 0 := by
    have T := recycled_calibration_singleton_room S g nu (fun t=>inv (t+J)) e 0 gp
      (fun t=>(shares t).2.2.1) (fun t=>ip _) ep GD (WL' _ _ invRoom)
    simpa only [awgn_div_zero_num _ ep] using T
  have sr i : RealConverges (fun t=>S t/(g t*z t i)) 0 := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>S t/(g t*z t i)) 0) ?_ ?_ i
    · intro l
      refine Fin.addCases (motive:=fun l=>RealConverges (fun t=>S t/(g t*z t (Fin.castAdd 1 l))) 0) ?_ ?_ l
      · intro i
        simpa only [z,entryJoin3_left] using shrinkA S sPos i (WL' _ _ (RA.scaleRoom i))
      · intro i
        simpa only [z,entryJoin3_middle] using shrinkB S sPos i (WL' _ _ (RB.scaleRoom i))
    · intro i
      simpa only [z,entryJoin3_right,dwt] using sd
  let pick : Fin (a+b)→Fin (((a+1)+(b+1))+1) := Fin.addCases
    (fun i : Fin a=>Fin.castAdd 1 (Fin.castAdd (b+1) i.succ))
    (fun i : Fin b=>Fin.castAdd 1 (Fin.natAdd (a+1) i.succ))
  let raw := fun t l=>compactSiteWeight (fun _ : Fin 1=>Z (t+J) (sites l)) 0
  let b0 := fun t=>entryJoin3 (fun _ : Fin (a+1)=>(0:R)) (fun i=>u (t+J)*pb.α (t+J) i) (fun _ : Fin 1=>0)
  let b1 := fun t=>entryJoin3 (fun _ : Fin (a+1)=>(0:R)) (fun _ : Fin (b+1)=>(0:R)) (fun _ : Fin 1=>inv (t+J))
  let Cal : Nat→Fin (((a+b)+1)+1)→Fin (((a+1)+(b+1))+1)→R := fun t=>
    Fin.cases (b0 t) (Fin.cases (b1 t) (fun i l=>if l=pick i then raw t l else 0))
  have rawL i j : RealConverges (fun t=>raw t i*X t i j) (v (sites i) j) := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>raw t i*X t i j) (v (sites i) j)) ?_ ?_ i
    · intro l
      refine Fin.addCases (motive:=fun l=>RealConverges (fun t=>raw t (Fin.castAdd 1 l)*X t (Fin.castAdd 1 l) j)
        (v (sites (Fin.castAdd 1 l)) j)) ?_ ?_ l
      · intro k;simpa only [raw,X,sites,entryJoin3_left] using WL' _ _ (RA.rawScaledL k j)
      · intro k;simpa only [raw,X,sites,entryJoin3_middle] using WL' _ _ (RB.rawScaledL k j)
    · intro l
      simpa only [raw,X,sites,entryJoin3_right,id] using WL' _ _ (YL j)
  have pickL i : v (sites (pick i))=E i.succ.succ := by
    refine Fin.addCases (motive:=fun i=>v (sites (pick i))=E i.succ.succ) ?_ ?_ i
    · intro i;simp only [pick,sites,entryJoin3_left,E,Fin.addCases_left,Fin.cases_succ]
    · intro i;simp only [pick,sites,entryJoin3_middle,E,Fin.addCases_right,Fin.cases_succ]
  have CL i j : RealConverges (fun t=>coordinates (X t) (Cal t i) j) (E i j) := by
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>coordinates (X t) (Cal t i) j) (E i j)) ?_ ?_ i
    · have E0 t : coordinates (X t) (Cal t 0) j=u (t+J)*coordinates (B₂ (t+J)) (pb.α (t+J)) j := by
        unfold coordinates
        rw [AwgnFieldProjection.finSum_partition (m:=((a+1)+(b+1))) (k:=1),
          AwgnFieldProjection.finSum_partition (m:=a+1) (k:=b+1)]
        simp only [Cal,b0,Fin.cases_zero,entryJoin3_left,entryJoin3_middle,entryJoin3_right,X,sites,
          AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add,AwgnFieldToolkit.add_zero,
          B₂,Z_B]
        rw [←AwgnFieldProjection.finSum_scale];congr 1;funext i;grind only
      simpa only [E0,E,Fin.cases_zero] using WL' _ _ (RB.macroL j)
    · intro i
      refine Fin.cases (motive:=fun i=>RealConverges (fun t=>coordinates (X t) (Cal t i.succ) j) (E i.succ j)) ?_ ?_ i
      · have E1 t : coordinates (X t) (Cal t (0:Fin ((a+b)+1)).succ) j=inv (t+J)*Y (t+J) j := by
          unfold coordinates
          rw [AwgnFieldProjection.finSum_partition (m:=((a+1)+(b+1))) (k:=1),
            AwgnFieldProjection.finSum_partition (m:=a+1) (k:=b+1)]
          simp only [Cal,b1,Fin.cases_succ,Fin.cases_zero,entryJoin3_left,entryJoin3_middle,entryJoin3_right,X,sites,
            AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add,AwgnFieldToolkit.add_zero,
            AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,Y]
        simpa only [E1,E,Fin.cases_succ,Fin.cases_zero,Y,inv,id] using WL' _ _ (YL j)
      · intro i
        have H t : coordinates (X t) (Cal t i.succ.succ) j=raw t (pick i)*X t (pick i) j := by
          unfold coordinates
          have M : (fun l=>Cal t i.succ.succ l*X t l j)=
              (fun l=>if l=pick i then raw t l*X t l j else 0) := by
            funext l;dsimp [Cal];split <;> grind only
          rw [M,AwgnFieldProjection.finSum_single]
        simpa only [H,pickL] using rawL (pick i) j
  have zeroBound i : ∀ t,realAbs (0/(g t*z t i))=0 := by
    intro t
    have p := mul_pos (gp t) (wpos t i)
    rw [awgn_div_zero_num _ p]
    unfold realAbs
    split <;> grind only
  have zeroRoom i (x : Nat→R) (xz : ∀ t,x t=0) :
      ∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (x t/(g t*z t i))≤M := by
    refine ⟨0,AwgnFieldToolkit.le_refl,0,fun t _=>?_⟩
    rw [xz,zeroBound]
    exact AwgnFieldToolkit.le_refl
  have bounds (x : Nat→R) (q : R) (L : RealConverges x q) :
      ∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (x t)≤M := by
    obtain ⟨M,Mp,N,H⟩ := eventual_bound _ _ L
    refine ⟨M,le_of_lt Mp,N,fun t ht=>?_⟩
    have L := H t ht
    unfold realAbs
    split <;> grind only
  have room0 i : ∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (b0 t i/(g t*z t i))≤M := by
    refine Fin.addCases (motive:=fun i=>∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (b0 t i/(g t*z t i))≤M) ?_ ?_ i
    · intro l
      refine Fin.addCases (motive:=fun l=>∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs
        (b0 t (Fin.castAdd 1 l)/(g t*z t (Fin.castAdd 1 l)))≤M) ?_ ?_ l
      · intro i
        exact zeroRoom _ _ (fun t=>by simp only [b0,entryJoin3_left])
      · intro i
        obtain ⟨M,Mp,N,H⟩ := eventual_bound _ _ (convergent_inverse_of_positive_limit _ _ cp GB)
        refine ⟨2*M,by grind only,N,fun t ht=>?_⟩
        simpa only [b0,z,entryJoin3_middle] using macro_basis_entry_bound _ _ _ _ _ _
          (RB.wp _) (pb.ap _ i) (gp t) (shares t).2.1 (boxB t i).1 (boxB t i).2.1 (H t ht).2
    · intro i
      exact zeroRoom _ _ (fun t=>by simp only [b0,entryJoin3_right])
  have invRoom' : RealConverges (fun t=>inv (t+J)/(g t*nu t)) (1/e) := by
    have L := recycled_calibration_singleton_room (fun t=>inv (t+J)) g nu (fun t=>inv (t+J))
      e 1 gp (fun t=>(shares t).2.2.1) (fun t=>ip _) ep GD ?_
    · exact L
    · have U t : inv (t+J)/inv (t+J)=1 := by
        have D := AwgnFieldToolkit.div_mul_cancel (a:=inv (t+J)) (show inv (t+J)≠0 by have H:=ip (t+J);grind only)
        have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show inv (t+J)≠0 by have H:=ip (t+J);grind only)
        have M : (inv (t+J)/inv (t+J)-1)*inv (t+J)=0 := by grind only
        have V := congrArg (fun z:R=>z*(1/inv (t+J))) M
        grind only
      simpa only [U] using limit_const 1
  have room1 i : ∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (b1 t i/(g t*z t i))≤M := by
    refine Fin.addCases (motive:=fun i=>∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (b1 t i/(g t*z t i))≤M) ?_ ?_ i
    · intro l
      refine Fin.addCases (motive:=fun l=>∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs
        (b1 t (Fin.castAdd 1 l)/(g t*z t (Fin.castAdd 1 l)))≤M) ?_ ?_ l
      · intro i;exact zeroRoom _ _ (fun t=>by simp only [b1,entryJoin3_left])
      · intro i;exact zeroRoom _ _ (fun t=>by simp only [b1,entryJoin3_middle])
    · intro i
      simpa only [b1,z,entryJoin3_right,dwt] using bounds _ _ invRoom'
  have rawRoom i : ∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (raw t i/(g t*z t i))≤M := by
    refine Fin.addCases (motive:=fun i=>∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (raw t i/(g t*z t i))≤M) ?_ ?_ i
    · intro l
      refine Fin.addCases (motive:=fun l=>∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs
        (raw t (Fin.castAdd 1 l)/(g t*z t (Fin.castAdd 1 l)))≤M) ?_ ?_ l
      · intro i
        simpa only [raw,sites,z,entryJoin3_left,IA,Z_A] using bounds _ _
          (shrinkA (fun t=>IA (t+J) i) (fun _=>le_of_lt (compact_weight_positive _ _)) i (WL' _ _ (RA.fine i)))
      · intro i
        simpa only [raw,sites,z,entryJoin3_middle,IB,Z_B] using bounds _ _
          (shrinkB (fun t=>IB (t+J) i) (fun _=>le_of_lt (compact_weight_positive _ _)) i (WL' _ _ (RB.fine i)))
    · intro i
      simpa only [raw,sites,z,entryJoin3_right,dwt] using bounds _ _ invRoom'
  have CR i j : ∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (Cal t i j/(g t*z t j))≤M := by
    refine Fin.cases (motive:=fun i=>∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (Cal t i j/(g t*z t j))≤M) (room0 j) ?_ i
    intro i
    refine Fin.cases (motive:=fun i=>∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (Cal t i.succ j/(g t*z t j))≤M) (room1 j) ?_ i
    intro i
    by_cases h : j=pick i
    · simpa only [Cal,Fin.cases_succ,h,ite_true] using rawRoom j
    · exact zeroRoom _ _ (fun t=>by simp only [Cal,Fin.cases_succ,h,ite_false])
  refine ⟨J,z,wpos,wmass,fun i j=>by simpa only [zl] using rates i j,?_,g,Cal,gp,?_,sr,CR,CL⟩
  · intro t i
    rw [RId]
    exact probe t i
  · intro j
    simpa only [RId,g] using scaled j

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
