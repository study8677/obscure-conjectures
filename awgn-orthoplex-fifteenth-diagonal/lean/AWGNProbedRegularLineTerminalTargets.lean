import AWGNProbedNegativeLineTargetRoutes
import AWGNMultistageRegularFixedProbesReady
import AWGNSimplexWithZeroMergeTargetEdges
import AWGNRegularPartialReserveClosed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 24000000 in
theorem probed_regular_line_with_terminal_activation_targets {m n r a e b f : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : ∀ i j,A i=A j→i=j)
    (p : Fin r→Fin n) (ρ : Fin r→Fin a) (pi : ∀ i j,p i=p j→i=j)
    (po : ∀ i,o (p i)=A (ρ i)) (co : ∀ i,(∃ j,o i=A j)→∃ q,p q=i)
    (hp : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (γ : Nat→Fin a→R) (γp : ∀ t i,0<γ t i) (γm : ∀ t,finSum (γ t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*γ t j/γ t i) 0)
    (E : Fin e→Fin (n+4)→R) (B : Fin (b+1)→CentroidBlock m)
    (bg : ∀ i,good (B i)) (bd : ∀ i a,B i≠A a)
    (v : CentroidBlock m→Fin (n+4)→R) (ω : CentroidBlock m→R)
    (bz : ∀ i,ω (B i)=0)
    (l : Fin (b+1)→R) (lp : ∀ j,0<l j)
    (lz : coordinates (fun j=>v (B j)) l=(fun _=>0))
    (Gd : CentroidBlock m) (gg : good Gd) (gd : ∀ i,Gd≠A i) (gz : ω Gd=0)
    (span : ∀ x : Fin (n+4)→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
       (∀ j,dot (v (B j)) x=0)→dot (v Gd) x≤0→∃ c:R,c≤0 ∧ x=(fun j=>c*v Gd j))
    (pc : SimplexCompactCovering W W0 Z o good B s K S v id)
    (pcp : 0<pc.weight)
    (bv : R) (bv0 : bv≤0) (bvE : pc.val=(fun j=>bv*v Gd j))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fa : ∀ i j,F i≠A j)
    (fb : ∀ i j,F i≠B j) (fi : Function.Injective F)
    (coefF : Fin f→R) (fn : ∀ i,coefF i≤0)
    (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (coefF i*v Gd j))
    (dp : 0<dot (v Gd) (v Gd))
    (K0 : 0≤K) (WI : CoordinateIndependent W0)
    (bGuard : ∀ i,B i≠Gd) (fGuard : ∀ i,F i≠Gd)
    (g : Nat→R) (gp : ∀ t,0<g t) (D : Nat→Fin e→Fin a→R)
    (DR : ∀ i j,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (D t i j/(g t*γ t j))≤C)
    (oldR : ∀ i,RealConverges (fun t=>s t/(g t*γ t i)) 0)
    (oldG : ∀ i j,i≠j→(NestedPairCoarseGauges s (fun t=>γ t i) (fun t=>γ t j)
      (fun t=>centroidRawProfile (Z t (A i))) (fun t=>centroidRawProfile (Z t (A j)))) ∨
      (NestedDirectedSharpGauges s (fun t=>γ t i) (fun t=>γ t j) (fun t=>K-dot (Z t (A i)) (Z t (A j)))))
    (joinI : CoordinateIndependent (joinVectors E (fun _ : Fin 1=>v Gd)))
    (joinW : ∀ i j,dot (W0 i) (joinVectors E (fun _ : Fin 1=>v Gd) j)=0)
    (terminalSpan : ∀ x : Fin (n+4)→R,(∀ i,dot (W0 i) x=0)→
      (∀ i,dot (joinVectors E (fun _ : Fin 1=>v Gd) i) x=0)→
      (∀ j,dot (v (B j)) x=0)→x=(fun _=>0)) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (γ t)
    let _P := fun t=>orthogonalResidual (fun i=>W t (p i)) (hp t) (U t)
    let V := fun t=>coordinates (fun i=>Z t (B i)) (pc.α t)
    let hw := frame.2.2.2.2.2.2.2.1
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ t i,dot (E i) (orthogonalResidual (W t) (hw t) (U t))=0) →
    (∀ i j,RealConverges (fun t=>coordinates (fun l=>orthogonalResidual (W t) (hw t) (Z t (A l))) (D t i) j) (E i j)) →
    (∀ j,RealConverges (fun t=>g t*orthogonalResidual (W t) (hw t) (U t) j) 0) →
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ((HasTargetDotEdges (f+2) (fun t (j : Fin (f+2))=>Fin.cases (U (σ t))
        (Fin.cases (V (σ t)) (fun i=>Z (σ t) (F i))) j)) ∨
       ∃ θ : Nat→Fin (a+1)→R,(∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
         HasTargetDotEdges (f+2) (fun t (j : Fin (f+2))=>Fin.cases
           (coordinates (fun i=>Z (σ t) (appendReservedOwner A Gd i)) (θ t))
           (Fin.cases (V (σ t)) (fun i=>Z (σ t) (F i))) j)) := by
  classical
  intro U P V hw inv probe DL small invL vl
  obtain ⟨σ,ss,route⟩ := probed_merge_bounded_or_divergent_negative_line W W0 WL Z o good s K H Q S G
    sp frame A ag ai p ρ pi po co hp γ γp γm rate E B bg bd v ω bz l lp lz Gd gg gd gz span
    pc pcp bv bv0 bvE F fg fa fb fi coefF fn fL dp probe invL vl
  rcases route with done|⟨c,cn,wL,pL,B0,F0,a0,b0,M,aa0,_,_,aL,bL,ML,err,axis,coef⟩
  · exact ⟨σ,ss,Or.inl done⟩
  let L := fun (Y : Nat→R) (c : R) (h : RealConverges Y c)=>limit_along_strict_steps Y c h σ ss
  let fσ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G σ ss frame
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0
  let z := fun t=>inv (σ t) Gd
  let vv := fun j=>c*v Gd j
  have vn j : dot (W0 j) (v Gd)=0 := by simpa only [joinVectors,Fin.addCases_right] using joinW j (Fin.natAdd e (0:Fin 1))
  have xn j : dot (W0 j) vv=0 := by
    dsimp [vv]
    rw [dot_scale_right_real,vn,AwgnFieldToolkit.mul_zero]
  have Ffull : ∀ j,RealConverges
      (fun t=>w t*orthogonalResidual (W (σ t)) (hw (σ t)) (U (σ t)) j) (vv j) :=
    (physical_union_normalized_limits (fun t=>W (σ t)) W0 (fun i j=>L _ _ (WL i j)) (fun t=>Z (σ t))
      o good (fun t=>s (σ t)) K H Q S G fσ p (fun i=>i) (fun i j h=>h) (fun i=>⟨p i,rfl⟩)
      (fun t=>hp (σ t)) (fun t=>hw (σ t)) (fun t=>U (σ t)) w vv xn pL).1
  have nz : ∃ j,vv j≠0 := by
    by_cases E : ∃ j,v Gd j≠0
    · obtain ⟨j,ne⟩ := E
      refine ⟨j,?_⟩
      intro H
      have D := AwgnFieldToolkit.div_mul_cancel (a:=1) (show c≠0 by grind only)
      change c*v Gd j=0 at H
      have R := congrArg (fun u:R=>u*(1/c)) H
      grind only
    · have H : v Gd=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>E ⟨j,h⟩))
      rw [H,AwgnFieldProjection.dot_zero_right] at dp
      exact False.elim (by grind only)
  have gap : RealConverges (fun t=>g (σ t)/w t) 0 := by
    obtain ⟨j,nz⟩ := nz
    exact vanishing_to_nonzero_scale_ratio (fun t=>orthogonalResidual (W (σ t)) (hw (σ t)) (U (σ t)) j)
      (fun t=>g (σ t)) w (vv j) nz (fun _=>compact_weight_positive _ _) (L _ _ (small j)) (Ffull j)
  have zg : RealConverges z 0 := by simpa only [z,gz] using L _ _ (invL _ gg)
  have defLimit : RealConverges (fun t=>w t*z t*(K-dot (U (σ t)) (Z (σ t) Gd))) (-(dot vv (v Gd))) :=
    nested_fine_macro_deficit_limit (fun t=>U (σ t)) (fun t=>Z (σ t) Gd) (fun t=>P (σ t)) (fun t=>Z (σ t) Gd)
      w z K vv (v Gd) (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      wL zg pL (fun j=>L _ _ (vl _ gg j))
      ⟨fun t=>(err t _ gg gd).1,a0,fun _=>0,aa0,fun _=>AwgnFieldToolkit.le_refl,
        aL,limit_const 0,fun t=>by rw [AwgnFieldToolkit.add_zero];exact (err t _ gg gd).2⟩
  let A' := appendReservedOwner A Gd
  have Ag i : good (A' i) := Fin.addCases (m:=a) (n:=1) (motive:=fun i=>good (A' i))
    (fun i=>by simpa only [A',append_reserved_owner_left] using ag i)
    (fun i=>by simpa only [A',append_reserved_owner_right] using gg) i
  have ai' := append_reserved_owner_injective A Gd (fun i j h=>ai i j h) (fun i=>Ne.symm (gd i))
  have bd' (b : CentroidBlock m) (bA : ∀ i,b≠A i) (bG : b≠Gd) j : b≠A' j :=
    Fin.addCases (m:=a) (n:=1) (motive:=fun j=>b≠A' j)
      (fun j=>by simpa only [A',append_reserved_owner_left] using bA j)
      (fun j=>by simpa only [A',append_reserved_owner_right] using bG) j
  have cn' : 0< -c := by grind only
  have an : vv=(fun j=> -(coordinates (fun _ : Fin 1=>v Gd) (fun _=> -c) j)) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    dsimp [vv]
    grind only
  obtain ⟨J,θ,θp,θm,rate',probe'⟩ := multistage_regular_fixed_probes_ready
    (fun t=>W (σ t)) W0 WI (fun i j=>L _ _ (WL i j)) E (fun _ : Fin 1=>v Gd) joinI joinW
    (fun t=>Z (σ t)) o good A (fun _ : Fin 1=>Gd) Ag ai' (fun t=>s (σ t)) w (fun t=>g (σ t))
    K H Q S G fσ K0 (fun t=>sp _) (fun t=>gp _) (fun _=>compact_weight_positive _ _) gap
    (fun t=>γ (σ t)) (fun t=>D (σ t)) (fun t=>γp _) (fun t=>γm _) (fun i j=>by
      obtain ⟨C,C0,N,H⟩ := DR i j
      exact ⟨C,C0,N,fun t ht=>H (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩)
    vv (fun _ : Fin 1=> -c) (fun _ : Fin 1=> -(dot vv (v Gd))) (fun _=>cn') an
    (fun i j=>L _ _ (DL i j)) (fun _ j=>L _ _ (vl _ gg j)) (fun _=>zg) Ffull (fun _=>defLimit)
    (fun i=>L _ _ (oldR i)) (fun i j ne=>(oldG i j ne).elim
      (fun H=>Or.inl (nested_pair_coarse_along ss H)) (fun H=>Or.inr (nested_sharp_along ss H)))
  let τ := fun t=>σ (t+J)
  have ts : StrictSteps τ := strict_steps_compose_sequences σ (fun t=>t+J) ss (fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J)
  let Lτ := fun (Y : Nat→R) (c : R) (h : RealConverges Y c)=>limit_along_strict_steps Y c h τ ts
  let fr' := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts frame
  let pc' := pc.rebase τ ts
  let tail := fun (Y : Nat→R) (c : R) (h : RealConverges Y c)=>convergence_after_common_tail Y c h J
  obtain ⟨σ',ss',done⟩ := simplex_with_zero_merge_target_edges (fun t=>W (τ t)) W0
    (fun i j=>Lτ _ _ (WL i j)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K H Q S G (fun t=>sp _) fr'
    A' Ag ai' θ θp θm rate' (joinVectors E (fun _ : Fin 1=>v Gd)) B bg
    (fun i=>bd' _ (bd i) (bGuard i)) v ω bz l lp lz terminalSpan pc' (fun j=>tail _ _ (B0 j))
    F fg (fun i=>bd' _ (fa i) (fGuard i)) fb (fun i j=>tail _ _ (F0 i j)) probe'
    (fun D h=>Lτ _ _ (invL D h)) (fun D h j=>Lτ _ _ (vl D h j))
  exact ⟨fun t=>τ (σ' t),strict_steps_compose_sequences τ σ' ts ss',Or.inr ⟨fun t=>θ (σ' t),fun t=>θp _,fun t=>θm _,done⟩⟩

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
