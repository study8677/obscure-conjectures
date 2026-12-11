import AWGNTripleSimplexConvexBalanceScaled
import AWGNPureTripleCalibrationBounds
import AWGNFiniteEnergyEmbedding
import AWGNDualCenteredPhysicalSimplexMergeFive
import AWGNThreeBlockRelativeRatioLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 48000000 in
theorem pure_triple_simplex_physical_calibrated {m n a b c d : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (_WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (B : Fin (b+1)→CentroidBlock m) (C : Fin (c+1)→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (cg : ∀ i,good (C i))
    (ai : Function.Injective A) (bi : Function.Injective B) (ci : Function.Injective C)
    (ba : ∀ i j,B i≠A j) (ca : ∀ i j,C i≠A j) (cb : ∀ i j,C i≠B j)
    (v : CentroidBlock m→Fin d→R)
    (pa : SimplexCompactCovering W W0 Z o good A s K S v id)
    (pb : SimplexCompactCovering W W0 Z o good B s K S v id)
    (pc : SimplexCompactCovering W W0 Z o good C s K S v id)
    (RA : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G frame v pa)
    (RB : CenteredSimplexPhysicalRates W W0 Z o good B s K H Q S G frame v pb)
    (RC : CenteredSimplexPhysicalRates W W0 Z o good C s K H Q S G frame v pc)
    (az : pa.weight=0) (bz : pb.weight=0) (cz : pc.weight=0)
    (r e : R) (rp : 0<r) (ep : 0<e)
    (anti : ∀ j,pa.val j+r*pb.val j+e*pc.val j=0) :
    let E : Fin ((((a+b)+c)+1)+1)→Fin d→R := Fin.cases pb.val
      (Fin.cases pc.val (entryJoin3 (fun i : Fin a=>v (A i.succ)) (fun i : Fin b=>v (B i.succ)) (fun i : Fin c=>v (C i.succ))))
    CoordinateIndependent E →
    let sites := entryJoin3 A B C
    ∃ J : Nat,∃ γ : Nat→Fin (((a+1)+(b+1))+(c+1))→R,
      (∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*zeroSelfDeficit (fun l=>Z (t+J) (sites l)) K i j*
        γ t j/γ t i) 0) ∧
      (∀ t i,dot (E i) (orthogonalResidual (W (t+J)) (frame.2.2.2.2.2.2.2.1 (t+J))
        (coordinates (fun j=>Z (t+J) (sites j)) (γ t)))=0) ∧
      ∃ g : Nat→R,∃ Cal : Nat→Fin ((((a+b)+c)+1)+1)→Fin (((a+1)+(b+1))+(c+1))→R,
        (∀ t,0<g t) ∧ (∀ j,RealConverges (fun t=>g t*orthogonalResidual (W (t+J)) (frame.2.2.2.2.2.2.2.1 (t+J))
          (coordinates (fun i=>Z (t+J) (sites i)) (γ t)) j) 0) ∧
        (∀ j,RealConverges (fun t=>s (t+J)/(g t*γ t j)) 0) ∧
        (∀ i j,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t i j/(g t*γ t j))≤C) ∧
        ∀ i j,RealConverges (fun t=>coordinates (fun l=>orthogonalResidual (W (t+J))
          (frame.2.2.2.2.2.2.2.1 (t+J)) (Z (t+J) (sites l))) (Cal t i) j) (E i j) := by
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
  obtain ⟨J,θ,χ,η,lam,mu,nu,shares,rAB,rAD,ms,boxA,boxB,boxC,probe,small⟩ :=
    triple_simplex_convex_balance_with_scaled_zero A₂ B₂ α IA β IB pa.ap pb.ap pa.am pb.am
      w u RA.wp RB.wp (fun i=>v (A i)) (fun i=>v (B i)) C₂ δ IC inv RC.wp pc.ap pc.am (fun i=>v (C i))
      pa.val pb.val pc.val r e rp ep RC.macroL RC.coarse RC.fine RC.rawScaledL anti EI
      RA.coarse RB.coarse RA.fine RB.fine RA.rawScaledL RB.rawScaledL RA.macroL RB.macroL
  let S := fun t=>s (t+J)
  let WL' := fun (Y : Nat→R) (h : R) (L : RealConverges Y h)=>convergence_after_common_tail Y h L J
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
  let z := fun t=>entryJoin3 (θ t) (χ t) (dwt t)
  have rates := three_block_entry_rates_from_pairwise S K AZ BZ DZ θ χ dwt abR adR bdR
  have wpos t i : 0<z t i := by
    refine Fin.addCases (m:=((a+1)+(b+1))) (n:=c+1) (motive:=fun i=>0<z t i) ?_ ?_ i
    · intro j
      refine Fin.addCases (m:=a+1) (n:=b+1) (motive:=fun j=>0<z t (Fin.castAdd (c+1) j)) ?_ ?_ j
      · intro j;simpa only [z,entryJoin3_left] using (boxA t j).1
      · intro j;simpa only [z,entryJoin3_middle] using (boxB t j).1
    · intro j;simpa only [z,entryJoin3_right] using (boxC t j).1
  have wmass t : finSum (z t)=1 := by
    unfold z entryJoin3
    rw [AwgnFieldProjection.finSum_partition (m:=((a+1)+(b+1))) (k:=c+1),
        AwgnFieldProjection.finSum_partition (m:=a+1) (k:=b+1)]
    simp only [Fin.addCases_left,Fin.addCases_right]
    change finSum (θ t)+finSum (χ t)+finSum (dwt t)=1
    rw [(ms t).1,(ms t).2.1,(ms t).2.2]
    exact (shares t).2.2.2
  have zl t : (fun i=>Z (t+J) (sites i))=entryJoin3 (AZ t) (BZ t) (DZ t) := by
    funext i
    refine Fin.addCases (m:=((a+1)+(b+1))) (n:=c+1)
      (motive:=fun i=>Z (t+J) (sites i)=entryJoin3 (AZ t) (BZ t) (DZ t) i) ?_ ?_ i
    · intro j
      refine Fin.addCases (m:=a+1) (n:=b+1) (motive:=fun j=>Z (t+J) (sites (Fin.castAdd (c+1) j))=
        entryJoin3 (AZ t) (BZ t) (DZ t) (Fin.castAdd (c+1) j)) ?_ ?_ j
      · intro j;simp only [sites,entryJoin3_left];rfl
      · intro j;simp only [sites,entryJoin3_middle];rfl
    · intro j;simp only [sites,entryJoin3_right];rfl
  refine ⟨J,z,wpos,wmass,fun i j=>by simpa only [zl] using rates i j,?_⟩
  have Eq t : coordinates (fun j=>Z (t+J) (sites j)) (z t)=
    (fun j=>coordinates (AZ t) (θ t) j+coordinates (BZ t) (χ t) j+coordinates (DZ t) (dwt t) j) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_partition (m:=((a+1)+(b+1))) (k:=c+1),
      AwgnFieldProjection.finSum_partition (m:=a+1) (k:=b+1)]
    simp only [sites,z,entryJoin3_left,entryJoin3_middle,entryJoin3_right,AZ,BZ,DZ,Z_A,Z_B,Z_D]
  have normal t : orthogonalResidual (W (t+J)) (hw (t+J))
      (coordinates (fun j=>Z (t+J) (sites j)) (z t))=
      (fun j=>coordinates (A₂ (t+J)) (θ t) j+coordinates (B₂ (t+J)) (χ t) j+coordinates (C₂ (t+J)) (dwt t) j) := by
    rw [Eq,orthogonal_residual_add_vectors,orthogonal_residual_add_vectors,
      weighted_projection_residual_commute,weighted_projection_residual_commute,weighted_projection_residual_commute]
  refine ⟨(fun t i=>by rw [normal];exact probe t i),?_⟩
  let g := fun t=>w (t+J)/lam t
  let Cal := fun t=>pureTripleCalRows u inv β δ IA IB IC (t+J)
  have gp t : 0<g t := (dual_positive_quantities_nonzero _ _ (RA.wp _) (shares t).1).2.2.2
  have gpL a : RealConverges (fun t=>g t*orthogonalResidual (W (t+J)) (hw (t+J))
      (coordinates (fun i=>Z (t+J) (sites i)) (z t)) a) 0 := by
    have eq t := congrFun (normal t) a
    simpa only [eq,g] using small a
  have compA a : ∃ C:R,0<C ∧ ∃ N,∀ t,N≤t→w (t+J)*α (t+J) a≤C*(g t*θ t a) :=
    pure_merge_calibration_block_comparison g lam (fun t=>w (t+J)) (fun t=>α (t+J) a) (fun t=>θ t a)
      gp (fun t=>(shares t).1) (fun _=>RA.wp _) (fun _=>pa.ap _ _) (fun t=>(boxA t a).1)
      (fun t=>(boxA t a).2.1) 1 (by grind only) (by
        have eq t : g t*lam t/w (t+J)=1 := by
          have X := AwgnFieldToolkit.div_mul_cancel (a:=w (t+J)) (show lam t≠0 by have p:=(shares t).1;grind only)
          have Y := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show w (t+J)≠0 by have p:=RA.wp (t+J);grind only)
          change g t*lam t=_ at X
          grind only
        simpa only [eq] using limit_const (1:R))
  have compB a : ∃ C:R,0<C ∧ ∃ N,∀ t,N≤t→u (t+J)*β (t+J) a≤C*(g t*χ t a) :=
    pure_merge_calibration_block_comparison g mu (fun t=>u (t+J)) (fun t=>β (t+J) a) (fun t=>χ t a)
      gp (fun t=>(shares t).2.1) (fun _=>RB.wp _) (fun _=>pb.ap _ _) (fun t=>(boxB t a).1)
      (fun t=>(boxB t a).2.1) r rp (by simpa only [g,show ∀ x y z u:R,(x/y)*z/u=x*(z/y)/u by intro;grind only] using rAB)
  have compC a : ∃ C:R,0<C ∧ ∃ N,∀ t,N≤t→inv (t+J)*δ (t+J) a≤C*(g t*dwt t a) :=
    pure_merge_calibration_block_comparison g nu (fun t=>inv (t+J)) (fun t=>δ (t+J) a) (fun t=>dwt t a)
      gp (fun t=>(shares t).2.2.1) (fun _=>RC.wp _) (fun _=>pc.ap _ _) (fun t=>(boxC t a).1)
      (fun t=>(boxC t a).2.1) e ep (by simpa only [g,show ∀ x y z u:R,(x/y)*z/u=x*(z/y)/u by intro;grind only] using rAD)
  have rooms (i : Fin (((a+1)+(b+1))+(c+1))) :
      RealConverges (fun t=>s (t+J)/(g t*z t i)) 0 ∧
      (∀ j,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t j i/(g t*z t i))≤C) := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>s (t+J)/(g t*z t i)) 0 ∧
      (∀ j,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t j i/(g t*z t i))≤C)) ?_ ?_ i
    · intro i
      refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>s (t+J)/(g t*z t (Fin.castAdd (c+1) i))) 0 ∧
        (∀ j,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t j (Fin.castAdd (c+1) i)/(g t*z t (Fin.castAdd (c+1) i)))≤C)) ?_ ?_ i
      · intro a
        obtain ⟨C,Cp,N,bd⟩ := compA a
        have sparse := pure_merge_sparse_calibration_room (fun t j=>Cal t j (Fin.castAdd (c+1) (Fin.castAdd (b+1) a)))
          (fun t=>IA (t+J) a) (fun t=>w (t+J)*α (t+J) a) (fun _=>mul_pos (RA.wp _) (pa.ap _ _))
          (WL' _ _ (RA.fine a)) (fun t j=>
            ((pure_triple_rows_entry_choices u inv β δ IA IB IC (t+J) j).1 a).elim Or.inl (fun h=>Or.inr (Or.inr h)))
        have run j := pure_merge_calibration_block_rooms (fun t=>s (t+J)) (fun t=>w (t+J)*α (t+J) a)
          (fun t=>g t*θ t a) (fun t=>Cal t j (Fin.castAdd (c+1) (Fin.castAdd (b+1) a)))
          (fun _=>frame.2.1 _) (fun _=>mul_pos (RA.wp _) (pa.ap _ _)) (fun t=>mul_pos (gp t) (boxA t a).1)
          C (le_of_lt Cp) N bd (WL' _ _ (RA.scaleRoom a)) (sparse j)
        simpa only [z,entryJoin3_left] using And.intro (run 0).1 (fun j=>(run j).2)
      · intro u₀
        obtain ⟨C,Cp,N,bd⟩ := compB u₀
        have sparse := pure_merge_sparse_calibration_room (fun t j=>Cal t j (Fin.castAdd (c+1) (Fin.natAdd (a+1) u₀)))
          (fun t=>IB (t+J) u₀) (fun t=>u (t+J)*β (t+J) u₀) (fun _=>mul_pos (RB.wp _) (pb.ap _ _))
          (WL' _ _ (RB.fine u₀)) (fun t j=>(pure_triple_rows_entry_choices u inv β δ IA IB IC (t+J) j).2.1 u₀)
        have run j := pure_merge_calibration_block_rooms (fun t=>s (t+J)) (fun t=>u (t+J)*β (t+J) u₀)
          (fun t=>g t*χ t u₀) (fun t=>Cal t j (Fin.castAdd (c+1) (Fin.natAdd (a+1) u₀)))
          (fun _=>frame.2.1 _) (fun _=>mul_pos (RB.wp _) (pb.ap _ _)) (fun t=>mul_pos (gp t) (boxB t u₀).1)
          C (le_of_lt Cp) N bd (WL' _ _ (RB.scaleRoom u₀)) (sparse j)
        simpa only [z,entryJoin3_middle] using And.intro (run 0).1 (fun j=>(run j).2)
    · intro j
      obtain ⟨C,Cp,N,bd⟩ := compC j
      have sparse := pure_merge_sparse_calibration_room (fun t i=>Cal t i (Fin.natAdd ((a+1)+(b+1)) j))
        (fun t=>IC (t+J) j) (fun t=>inv (t+J)*δ (t+J) j) (fun _=>mul_pos (RC.wp _) (pc.ap _ _))
        (WL' _ _ (RC.fine j)) (fun t i=>(pure_triple_rows_entry_choices u inv β δ IA IB IC (t+J) i).2.2 j)
      have run i := pure_merge_calibration_block_rooms (fun t=>s (t+J)) (fun t=>inv (t+J)*δ (t+J) j)
        (fun t=>g t*dwt t j) (fun t=>Cal t i (Fin.natAdd ((a+1)+(b+1)) j))
        (fun _=>frame.2.1 _) (fun _=>mul_pos (RC.wp _) (pc.ap _ _)) (fun t=>mul_pos (gp t) (boxC t j).1)
        C (le_of_lt Cp) N bd (WL' _ _ (RC.scaleRoom j)) (sparse i)
      simpa only [z,entryJoin3_right] using And.intro (run 0).1 (fun j=>(run j).2)
  refine ⟨g,Cal,gp,gpL,(fun j=>(rooms j).1),(fun i j=>(rooms j).2 i),?_⟩
  intro i j
  have pointwise t : (fun l=>orthogonalResidual (W (t+J)) (hw (t+J)) (Z (t+J) (sites l)))=
      entryJoin3 (A₂ (t+J)) (B₂ (t+J)) (C₂ (t+J)) := by
    funext l
    refine Fin.addCases (motive:=fun l=>orthogonalResidual (W (t+J)) (hw (t+J)) (Z (t+J) (sites l))=
      entryJoin3 (A₂ (t+J)) (B₂ (t+J)) (C₂ (t+J)) l) ?_ ?_ l
    · intro l
      refine Fin.addCases (motive:=fun l=>orthogonalResidual (W (t+J)) (hw (t+J)) (Z (t+J) (sites (Fin.castAdd (c+1) l)))=
        entryJoin3 (A₂ (t+J)) (B₂ (t+J)) (C₂ (t+J)) (Fin.castAdd (c+1) l)) ?_ ?_ l
      · intro l; simp only [sites,A₂,Z_A,entryJoin3_left]
      · intro l; simp only [sites,B₂,Z_B,entryJoin3_middle]
    · intro l; simp only [sites,C₂,Z_D,entryJoin3_right]
  have res := pure_triple_calibration_rows_limits A₂ B₂ C₂ u inv β δ IA IB IC
    (fun a=>v (A a)) (fun a=>v (B a)) (fun a=>v (C a)) pb.val pc.val
    RB.macroL RC.macroL RA.rawScaledL RB.rawScaledL RC.rawScaledL i j
  simpa only [pointwise,Cal,E] using WL' _ _ res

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
