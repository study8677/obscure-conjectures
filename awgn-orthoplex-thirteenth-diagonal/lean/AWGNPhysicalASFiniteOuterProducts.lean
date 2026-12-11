import AWGNPhysicalCompanionScoreGlue
import AWGNASExternalFiniteScore

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg le_of_lt mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

theorem convergence_from_tail_zero (X : Nat→R) (J : Nat)
    (tail : RealConverges (fun t=>X (t+J)) 0) : RealConverges X 0 := by
  intro ε ep
  obtain ⟨N,H⟩ := tail ε ep
  refine ⟨N+J,fun t ht=>?_⟩
  have T := H (t-J) (by omega)
  simpa only [Nat.sub_add_cancel (show J≤t by omega)] using T

set_option maxHeartbeats 4400000 in
theorem physical_AS_finite_outer_products {m n d a b ra rb : Nat}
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
    (one : ∀ t,lam t+mu t=1) (sL : RealConverges s 0)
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
    RealConverges (fun t=>s t*s t*s t*s t*D t*(mu t*LA t+lam t*LB t)) 0 →
    let P_AS := fun t=>orthogonalResidual (Wp t) (hi t) (Pre t)
    ∀ i, (∀ j,o i≠A j) → (∀ j,o i≠B j) →
      ∀ F:R,0≤F→(∀ t,N t (o i)≤F) →
      ∀ c C : Nat→R,∀ C0:R,
        (∀ t,0≤C t) → RealConverges C C0 → (∀ t,realAbs (c t)≤s t*C t) →
        RealConverges (fun t=>dot (P_AS t) (W t i)*c t) 0 := by
  intro N X Y PA PB U V Wp P Rb Pre D NA NB la lb pos restA restB free P_AS i noA noB F F0 NFi c C C0 Cnon CL ccap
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
  have pa0 t : 0≤PA t := AwgnFieldProjection.finSum_nonneg _ (fun i=>mul_nonneg (a0 t i) (centroid_raw_profile_nonneg _))
  have q0 t : 0≤PB t := AwgnFieldProjection.finSum_nonneg _ (fun i=>mul_nonneg (b0 t i) (centroid_raw_profile_nonneg _))
  have dA := dual_convex_profile_bounds α (fun t i=>N t (A i)) s (fun t i=>site_profile_ge_one (fun _ : Fin 1=>Z t (A i)) 0)
    a0 α1 s0 (fun i=>shr _ (ag i))
  have dB := dual_convex_profile_bounds β (fun t i=>N t (B i)) s (fun t i=>site_profile_ge_one (fun _ : Fin 1=>Z t (B i)) 0)
    b0 β1 s0 (fun i=>shr _ (bg i))
  obtain ⟨_,_,_,_,_,_,_,_,freeA⟩ := physical_adjusted_own_packet W Z o good s K H Q S G fa A ag pA ia oa pa ha
    α θ lam LA a0 α1 θ0 l0 LA0 domA NA la
  obtain ⟨_,_,_,_,_,_,_,_,freeB⟩ := physical_adjusted_own_packet W Z o good s K H Q S G fa B bg pB ib ob pb hb
    β γ mu LB b0 β1 γ0 m0 LB0 domB NB lb
  obtain ⟨K0,k0,out⟩ := physical_AS_extra_projection W Z o good s K H Q S G fa A B ag bg AB p pi oa ob pa pb hi ha hb
    α θ β γ lam mu LA LB sp lp mp αp βp α1 β1 θ0 γ0 LA0 LB0 domA domB NA NB la lb pos restA restB
  obtain ⟨J,JR⟩ := (out 0).2
  let Ma := fun t=>2*K0*(mu t*s t*D t)
  let Mb := fun t=>2*K0*(lam t*s t*D t)
  let ρ := fun t=>s t*s t*(Ma t*LA t+Mb t*LB t)
  let p0 := fun t=>4*Q*F*(s t*PA t+s t*PB t)
  have pf : RealConverges p0 0 := by
    have L := limit_add _ _ _ _ dA.2.2.2 dB.2.2.2
    rw [AwgnFieldToolkit.zero_add] at L
    exact dual_scale_const_limit _ (4*Q*F) L
  have rr : RealConverges (fun t=>s t*ρ t) 0 := by
    have L := dual_scale_const_limit _ (2*K0) free
    have E : (fun t=>(2*K0)*(s t*s t*s t*s t*D t*(mu t*LA t+lam t*LB t)))=(fun t=>s t*ρ t) :=
      funext (fun t=>by dsimp [ρ,Ma,Mb];grind only)
    rwa [E] at L
  have prepos t : realAbs (dot (W t i) (Pre t))≤p0 t := by
    have A := freeA t i noA
    have B := freeB t i noB
    have E (w a b : Fin d→R) : dot w (fun j=>a j+b j)=dot w a+dot w b := by
      rw [dot_comm w,dot_add_left_real,dot_comm a,dot_comm b]
    unfold Pre
    rw [E]
    have pb0 := mul_nonneg (by grind only : (0:R)≤4) Q0
    have n0 : 0≤N t (o i) := centroid_raw_profile_nonneg _
    have HA : lam t*N t (o i)≤F := by
      have H := mul_le_mul_of_nonneg_right (show lam t≤1 by have T:=one t;have U:=m0 t;grind only) n0
      exact le_trans (le_trans H (by grind only)) (NFi t)
    have HB : mu t*N t (o i)≤F := by
      have H := mul_le_mul_of_nonneg_right (show mu t≤1 by have T:=one t;have U:=l0 t;grind only) n0
      exact le_trans (le_trans H (by grind only)) (NFi t)
    have RA := mul_le_mul_of_nonneg_left HA (mul_nonneg pb0 (mul_nonneg (s0 t) (pa0 t)))
    have RB := mul_le_mul_of_nonneg_left HB (mul_nonneg pb0 (mul_nonneg (s0 t) (q0 t)))
    change realAbs (dot (W t i) (P t)+dot (W t i) (Rb t))≤_
    have L := realAbs_bounds (dot (W t i) (P t))
    have Rr := realAbs_bounds (dot (W t i) (Rb t))
    dsimp [p0]
    conv => lhs; unfold realAbs
    split <;> grind only
  let Gf : R := ((ra+rb:Nat):R)*H*F
  have Gf0 : 0≤Gf := mul_nonneg (mul_nonneg (nat_real_nonnegative _) H0) F0
  have coarseRow t (ht : J≤t) :
      realAbs (dot (P_AS t) (W t i))≤p0 t+Gf*ρ t := by
    let Np := fun j=>N t (o (p j))
    have na j : Np (Fin.castAdd rb j)≤LA t*α t (oa j) := by unfold Np;rw [pa];exact NA t _
    have nb j : Np (Fin.natAdd ra j)≤LB t*β t (ob j) := by unfold Np;rw [pb];exact NB t _
    have g j : realAbs (dot (W t i) (Wp t j))≤(H*(s t*s t))*F*Np j := by
      have Ne : i≠p j := by
        refine Fin.addCases (motive:=fun j=>i≠p j) (fun j E=>?_) (fun j E=>?_) j
        · have eq := congrArg o E;rw [pa] at eq; exact noA _ eq
        · have eq := congrArg o E;rw [pb] at eq; exact noB _ eq
      have E : axisDefect (W t) i (p j)= -(dot (W t i) (Wp t j)) := by unfold Wp; simp only [axisDefect,Ne,ite_false];grind only
      have B := gc t i (p j)
      rw [E] at B
      have F := mul_le_mul_of_nonneg_right (NFi t)
        (mul_nonneg (mul_nonneg H0 (mul_nonneg (s0 t) (s0 t))) (centroid_raw_profile_nonneg (Z t (o (p j)))))
      unfold realAbs at B ⊢
      split at B <;> split <;> dsimp [Np] <;> grind only
    have A j : realAbs (projectionCoefficients (Wp t) (hi t) (Pre t) (Fin.castAdd rb j))≤Ma t/α t (oa j) := by
      have C:=(JR t ht).1 j;dsimp [Ma];exact le_trans C (by grind only)
    have B j : realAbs (projectionCoefficients (Wp t) (hi t) (Pre t) (Fin.natAdd ra j))≤Mb t/β t (ob j) := by
      have C:=(JR t ht).2 j;dsimp [Mb];exact le_trans C (by grind only)
    have Ma0 := mul_nonneg (mul_nonneg (mul_nonneg (show (0:R)≤2 by grind only) k0)
      (mul_nonneg (mul_nonneg (m0 t) (s0 t)) (out t).1)) (LA0 t)
    have Mb0 := mul_nonneg (mul_nonneg (mul_nonneg (show (0:R)≤2 by grind only) k0)
      (mul_nonneg (mul_nonneg (l0 t) (s0 t)) (out t).1)) (LB0 t)
    rw [dot_comm (P_AS t)]
    exact two_block_external_projection_coarse (Wp t) (Pre t) (W t i) (hi t) Np (fun j=>α t (oa j)) (fun j=>β t (ob j))
      (Ma t) (Mb t) (LA t) (LB t) H F (s t) (p0 t) H0 (s0 t) F0 Ma0 Mb0 (fun _=>centroid_raw_profile_nonneg _)
      (fun _=>αp _ _) (fun _=>βp _ _) na nb g (prepos t) A B
  apply convergence_from_tail_zero _ J
  exact exterior_finite_row_product_vanishes (fun t=>dot (P_AS (t+J)) (W (t+J) i)) (fun t=>c (t+J))
    (fun t=>s (t+J)) (fun _=>Gf) (fun t=>C (t+J)) (fun t=>p0 (t+J)) (fun t=>ρ (t+J)) Gf C0
    (fun _=>s0 _) (fun _=>Gf0) (fun _=>Cnon _) (convergence_after_common_tail _ _ sL J) (limit_const Gf)
    (convergence_after_common_tail _ _ CL J) (convergence_after_common_tail _ _ pf J)
    (convergence_after_common_tail _ _ rr J) (fun t=>coarseRow _ (by omega)) (fun _=>ccap _)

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
