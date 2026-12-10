import AWGNPhysicalAdjustedOwnPacket
import AWGNMergeOwnerTwoBlockBridge

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_of_lt div_mul_cancel le_trans)

theorem axis_defect_under_row_embedding {n r d : Nat}
    (W : Fin n→Fin d→R) (p : Fin r→Fin n) (inj : ∀ i j,p i=p j→i=j) (i j : Fin r) :
    axisDefect (fun a=>W (p a)) i j=axisDefect W (p i) (p j) := by
  by_cases h : i=j
  · subst j; simp [axisDefect]
  · have no : p i≠p j := fun z=>h (inj i j z)
    simp [axisDefect,h,no]

set_option maxHeartbeats 4400000 in
theorem physical_AS_extra_projection {m n d a b ra rb : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R)
    (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ j,good (B j)) (AB : ∀ i j,A i≠B j)
    (p : Fin (ra+rb)→Fin n) (pi : ∀ i j,p i=p j→i=j)
    (oa : Fin ra→Fin a) (ob : Fin rb→Fin b)
    (pa : ∀ i,o (p (Fin.castAdd rb i))=A (oa i)) (pb : ∀ j,o (p (Fin.natAdd ra j))=B (ob j))
    (hi : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (ha : ∀ t,CoordinateIndependent (fun i : Fin ra=>W t (p (Fin.castAdd rb i))))
    (hb : ∀ t,CoordinateIndependent (fun j : Fin rb=>W t (p (Fin.natAdd ra j))))
    (α θ : Nat→Fin a→R) (β γ : Nat→Fin b→R) (lam mu LA LB : Nat→R)
    (sp : ∀ t,0<s t) (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t)
    (αp : ∀ t i,0<α t i) (βp : ∀ t j,0<β t j)
    (α1 : ∀ t,finSum (α t)=1) (β1 : ∀ t,finSum (β t)=1)
    (θ0 : ∀ t i,0≤θ t i) (γ0 : ∀ t j,0≤γ t j)
    (LA0 : ∀ t,0≤LA t) (LB0 : ∀ t,0≤LB t)
    (domA : ∀ t i,θ t i≤2*lam t*α t i) (domB : ∀ t j,γ t j≤2*mu t*β t j) :
    let N := fun t D=>centroidRawProfile (Z t D)
    let X := fun t i=>Z t (A i)
    let Y := fun t j=>Z t (B j)
    let PA := fun t=>finSum (fun i=>α t i*N t (A i))
    let PB := fun t=>finSum (fun j=>β t j*N t (B j))
    let U := fun t=>coordinates (X t) (θ t)
    let V := fun t=>coordinates (Y t) (γ t)
    let Wp := fun t i=>W t (p i)
    let P := fun t=>orthogonalResidual (fun i : Fin ra=>Wp t (Fin.castAdd rb i)) (ha t) (U t)
    let Rb := fun t=>orthogonalResidual (fun j : Fin rb=>Wp t (Fin.natAdd ra j)) (hb t) (V t)
    let Pre := fun t j=>P t j+Rb t j
    let D := fun t=>K-dot (coordinates (X t) (α t)) (coordinates (Y t) (β t))
    (∀ t i,N t (A i)≤LA t*α t i) →
    (∀ t j,N t (B j)≤LB t*β t j) →
    RealConverges (fun t=>s t*s t*LA t*PA t) 0 →
    RealConverges (fun t=>s t*s t*LB t*PB t) 0 →
    (∃ J,∀ t,J≤t→0<D t) →
    (∀ i,RealConverges (fun t=>(mu t/lam t)*(s t*s t*D t/(α t i*α t i))) 0) →
    (∀ j,RealConverges (fun t=>(lam t/mu t)*(s t*s t*D t/(β t j*β t j))) 0) →
    let e := fun t=>projectionCoefficients (Wp t) (hi t) (Pre t)
    ∃ k : R,0≤k ∧ ∀ t,0≤D t ∧
      ∃ J, ∀ j,J≤j→
        (∀ i,realAbs (e j (Fin.castAdd rb i))≤2*k*((mu j*s j*D j)/α j (oa i))) ∧
        (∀ i,realAbs (e j (Fin.natAdd ra i))≤2*k*((lam j*s j*D j)/β j (ob i))) := by
  intro N X Y PA PB U V Wp P Rb Pre D NA NB la lb pos restA restB e
  have fa : PhysicalMixedFrameTail Z W o good s K H Q S G := frame
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,hW,_,own,same,gc,xc,sm,gs,xs,cap⟩ := frame
  let pA := fun (i : Fin ra)=>p (Fin.castAdd rb i)
  let pB := fun (j : Fin rb)=>p (Fin.natAdd ra j)
  have ia : ∀ i j,pA i=pA j→i=j := fun i j h=>Fin.ext
    (congrArg (fun z : Fin (ra+rb)=>z.val) (pi (Fin.castAdd rb i) (Fin.castAdd rb j) h))
  have ib : ∀ i j,pB i=pB j→i=j := fun i j h=>by
    have J := congrArg Fin.val (pi (Fin.natAdd ra i) (Fin.natAdd ra j) h)
    apply Fin.ext
    change ra+i.val=ra+j.val at J
    omega
  have l0 t := le_of_lt (lp t)
  have m0 t := le_of_lt (mp t)
  have a0 t i := le_of_lt (αp t i)
  have b0 t i := le_of_lt (βp t i)
  obtain ⟨_,kA,_,_,ka0,kaL,_,axA,_⟩ := physical_adjusted_own_packet W Z o good s K H Q S G fa A ag pA ia oa pa ha
    α θ lam LA a0 α1 θ0 l0 LA0 domA NA la
  obtain ⟨_,kB,_,_,kb0,kbL,_,axB,_⟩ := physical_adjusted_own_packet W Z o good s K H Q S G fa B bg pB ib ob pb hb
    β γ mu LB b0 β1 γ0 m0 LB0 domB NB lb
  obtain ⟨Ka,Kap,Kab⟩ := dual_global_positive_bound_of_convergence kA _ kaL
  obtain ⟨Kb,Kbp,Kbb⟩ := dual_global_positive_bound_of_convergence kB _ kbL
  let k := Ka+Kb
  have k0 : 0≤k := by dsimp [k];grind only
  have ka t : kA t≤k := by have H:=(realAbs_bounds (kA t)).2.2;have J:=Kab t;dsimp [k];grind only
  have kb t : kB t≤k := by have H:=(realAbs_bounds (kB t)).2.2;have J:=Kbb t;dsimp [k];grind only
  have xy t i j : dot (X t i) (Y t j)≤K := cap t _ _ (ag i) (bg j) (AB i j)
  have entries t := dual_cross_deficit_entry_budget (X t) (Y t) (α t) (β t) K (a0 t) (b0 t) (α1 t) (β1 t) (xy t)
  let c := (1:R)/(2*((((ra+rb):Nat):R)+1))
  have nn : 0≤(((ra+rb:Nat):R)) := nat_real_nonnegative _
  have den : 0<2*((((ra+rb):Nat):R)+1) := by grind only
  have cp : 0<c := inverse_positive_of_positive _ den
  have cm : c*((ra+rb:Nat):R)≤1/2 := by
    have H := div_mul_cancel (a:=1) (show 2*((((ra+rb):Nat):R)+1)≠0 by grind only)
    change c*(2*((((ra+rb):Nat):R)+1))=1 at H
    grind only
  obtain ⟨J,rates⟩ := merged_owned_scale_tail s lam mu D PA PB LA LB α β H G c G0 cp sp lp mp αp βp pos la lb restA restB
  refine ⟨k,k0,fun t=>⟨(entries t).1,J,fun j hj=>?_⟩⟩
  obtain ⟨Ma,Mb,g0,sA,sB,xA,xB⟩ := rates j hj
  let Np := fun i=>N j (o (p i))
  have na i : Np (Fin.castAdd rb i)≤LA j*α j (oa i) := by unfold Np;rw [pa];exact NA j _
  have nb i : Np (Fin.natAdd ra i)≤LB j*β j (ob i) := by unfold Np;rw [pb];exact NB j _
  have ma i : α j (oa i)*Np (Fin.castAdd rb i)≤PA j := by
    unfold Np
    rw [pa]
    exact finite_sum_entry_le (fun i=>α j i*N j (A i)) (fun i=>mul_nonneg (a0 j i) (centroid_raw_profile_nonneg _)) (oa i)
  have mb i : β j (ob i)*Np (Fin.natAdd ra i)≤PB j := by
    unfold Np
    rw [pb]
    exact finite_sum_entry_le (fun i=>β j i*N j (B i)) (fun i=>mul_nonneg (b0 j i) (centroid_raw_profile_nonneg _)) (ob i)
  have gc' i l : realAbs (axisDefect (Wp j) i l)≤H*(s j*s j)*Np i*Np l := by
    rw [axis_defect_under_row_embedding (W j) p pi]
    exact gc j (p i) (p l)
  have ab i l : realAbs (axisDefect (Wp j) (Fin.castAdd rb i) (Fin.natAdd ra l))*
      (α j (oa i)*β j (ob l))≤G*(s j*s j)*D j := by
    rw [axis_defect_under_row_embedding (W j) p pi]
    have b := gs j (pA i) (pB l) (by dsimp [pA,pB];rw [pa,pb];exact AB _ _)
    dsimp [pA,pB] at b
    rw [pa,pb] at b
    have h := mul_le_mul_of_nonneg_right b (mul_nonneg (a0 j (oa i)) (b0 j (ob l)))
    have q := mul_le_mul_of_nonneg_left ((entries j).2 (oa i) (ob l)) (mul_nonneg G0 (mul_nonneg (s0 j) (s0 j)))
    dsimp [X,Y,D] at *
    grind only
  have ba i l : realAbs (axisDefect (Wp j) (Fin.natAdd ra l) (Fin.castAdd rb i))*
      (α j (oa i)*β j (ob l))≤G*(s j*s j)*D j := by
    rw [axis_defect_under_row_embedding (W j) p pi]
    have b := gs j (pB l) (pA i) (by dsimp [pA,pB];rw [pa,pb];exact Ne.symm (AB _ _))
    dsimp [pA,pB] at b
    rw [pa,pb,dot_comm (Z j (B (ob l)))] at b
    have h := mul_le_mul_of_nonneg_right b (mul_nonneg (a0 j (oa i)) (b0 j (ob l)))
    have q := mul_le_mul_of_nonneg_left ((entries j).2 (oa i) (ob l)) (mul_nonneg G0 (mul_nonneg (s0 j) (s0 j)))
    dsimp [X,Y,D] at *
    grind only
  have DA i : realAbs (dot (Rb j) (Wp j (Fin.castAdd rb i)))≤
      k*mu j*s j*(K-dot (X j (oa i)) (coordinates (Y j) (β j))) := by
    have C := axB j (pA i) (fun l=>by dsimp [pA];rw [pa];exact AB _ _)
    dsimp [pA] at C
    rw [pa,dot_comm (W j (p (Fin.castAdd rb i))),dot_comm (coordinates (Y j) (β j))] at C
    have h := centroid_dot_cap (Y j) (β j) (X j (oa i)) K (β1 j) (b0 j)
      (fun l=>by rw [dot_comm];exact xy j _ _)
    rw [dot_comm (coordinates (Y j) (β j))] at h
    have Lr := mul_le_mul_of_nonneg_left (kb j) (mul_nonneg (mul_nonneg (m0 j) (s0 j))
      (show 0≤K-dot (X j (oa i)) (coordinates (Y j) (β j)) by grind only))
    apply le_trans C
    grind only
  have DB i : realAbs (dot (P j) (Wp j (Fin.natAdd ra i)))≤
      k*lam j*s j*(K-dot (Y j (ob i)) (coordinates (X j) (α j))) := by
    have C := axA j (pB i) (fun l=>by dsimp [pB];rw [pb];exact Ne.symm (AB _ _))
    dsimp [pB] at C
    rw [pb,dot_comm (W j (p (Fin.natAdd ra i))),dot_comm (coordinates (X j) (α j))] at C
    have h := centroid_dot_cap (X j) (α j) (Y j (ob i)) K (α1 j) (a0 j) (fun l=>xy j _ _)
    rw [dot_comm (coordinates (X j) (α j))] at h
    have Lr := mul_le_mul_of_nonneg_left (ka j) (mul_nonneg (mul_nonneg (l0 j) (s0 j))
      (show 0≤K-dot (Y j (ob i)) (coordinates (X j) (α j)) by grind only))
    apply le_trans C
    grind only
  exact merged_owned_two_block_bridge (Wp j) (hi j) (ha j) (hb j) (X j) (Y j) oa ob (θ j) (α j) (γ j) (β j)
    Np K (s j) (lam j) (mu j) H G k (LA j) (LB j) (PA j) (PB j) c (s0 j) H0 k0 (lp j) (mp j)
    (αp j) (βp j) (α1 j) (β1 j) (fun i=>centroid_raw_profile_nonneg _) cm
    na nb ma mb gc' (xy j) Ma Mb ab ba sA sB (fun i=>xA (oa i)) (fun i=>xB (ob i)) DA DB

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
