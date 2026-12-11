import AWGNTripleSimplexConvexBalance
import AWGNDualCenteredPhysicalSimplexMergeFive
import AWGNThreeBlockRelativeRatioLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem triple_simplex_physical_ready {m n a b c d : Nat}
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
  obtain ⟨J,θ,χ,η,lam,mu,nu,shares,rAB,rAD,ms,boxA,boxB,boxC,probe⟩ :=
    triple_simplex_convex_balance A₂ B₂ α IA β IB pa.ap pb.ap pa.am pb.am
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
  intro t i
  have Eq : coordinates (fun j=>Z (t+J) (sites j)) (z t)=
    (fun j=>coordinates (AZ t) (θ t) j+coordinates (BZ t) (χ t) j+coordinates (DZ t) (dwt t) j) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_partition (m:=((a+1)+(b+1))) (k:=c+1),
      AwgnFieldProjection.finSum_partition (m:=a+1) (k:=b+1)]
    simp only [sites,z,entryJoin3_left,entryJoin3_middle,entryJoin3_right,AZ,BZ,DZ,Z_A,Z_B,Z_D]
  rw [Eq,orthogonal_residual_add_vectors,orthogonal_residual_add_vectors,
    weighted_projection_residual_commute,weighted_projection_residual_commute,weighted_projection_residual_commute]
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
