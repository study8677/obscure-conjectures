import AWGNPhysicalPairSingletonOwnerUnion
import AWGNPhysicalPairSingletonReferenceGeometry
import AWGNOneDivergentPairSingletonPhysical

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos)

private theorem residual_owner_frame_eq {r d : Nat}
    (U V : Fin r→Fin d→R) (e : U=V) (hU : CoordinateIndependent U)
    (hV : CoordinateIndependent V) (x : Fin d→R) :
    orthogonalResidual U hU x=orthogonalResidual V hV x := by
  subst V
  rfl

set_option maxHeartbeats 4000000 in
theorem physical_initial_divergent_retune {m n f : Nat}
    (W : Nat→Fin n→Fin (n+3)→R) (W0 : Fin n→Fin (n+3)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+3)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t)
    (A B : Fin 2→CentroidBlock m) (T : CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (ba : ∀ i j,B i≠A j)
    (tg : good T) (ta : ∀ i,T≠A i) (tb : ∀ i,T≠B i)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i))
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (ft : ∀ i,F i≠T)
    (X : Fin f→Fin (n+3)→R) (xl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (X i j))
    (cover : ∀ i,(∀ j,o i≠A j)→o i≠T→(∀ j,o i≠B j)→∃ j,o i=F j)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+3)→R)
    (wL : ∀ D,good D→RealConverges (fun t=>rawCentroidInverse Z t D) (ω D))
    (vL : ∀ D,good D→∀ j,RealConverges (fun t=>rawCentroidInverse Z t D*Z t D j) (v D j))
    (mass : ∀ D,good D→ω D+coordSize (v D)=1)
    (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0) (tz : ω T=0)
    (cA cB : R) (ca : 0<cA) (cb : 0<cB)
    (ra : ∀ j,v (A 1) j= -(cA*v (A 0) j)) (rb : ∀ j,v (B 1) j= -(cB*v (B 0) j))
    (ab : dot (v (A 0)) (v (B 0))=0) (ast : dot (v (A 0)) (v T)=0) (bst : dot (v (B 0)) (v T)=0)
    (a : PhysicalPairInitialPacket W W0 o A Z good s K S v)
    (b : PhysicalPairInitialPacket W W0 o B Z good s K S v)
    (al : a.L=0) (c : R) (cl : c<0) (aq : ∀ j,a.q j=c*v T j)
    (bzero : ∀ j,RealConverges (fun t=>b.projected t j) 0) :
    ∃ J : Nat,∃ θ β : Nat→Fin 2→R,∃ mu : Nat→R,
      (∀ t,finSum (θ t)+mu t=1 ∧ 0<mu t) ∧ (∀ t i,0<θ t i ∧ 0<β t i) ∧
      (∀ t,finSum (β t)=1) ∧
      let M := fun t j=>coordinates (fun i=>Z (t+J) (A i)) (θ t) j+mu t*Z (t+J) T j
      let V := fun t=>coordinates (fun i=>Z (t+J) (B i)) (β t)
      RealConverges (fun t=>dot (M t) (V t)) 0 ∧
      (∀ i,RealConverges (fun t=>dot (M t) (Z (t+J) (F i))) 0) ∧
      ∀ i,RealConverges (fun t=>dot (V t) (Z (t+J) (F i))) 0 := by
  classical
  have fr := frame
  obtain ⟨shr,_,_,_,_,_,og,hW,_,_,_,gc,xc,_,_,_,_⟩ := fr
  obtain ⟨r,u,pij,pa,pt,hp,ht,isB,ol,mask,bc,part⟩ :=
    physical_pair_initial_owner_union W W0 hW o A B T Z good s K S v a b ta
  let p : Fin (a.r+r)→Fin n := Fin.addCases a.p u
  let live := fun i=>(∀ j,o i≠A j) ∧ o i≠T ∧ ∀ k,o i≠B k
  have hA t : CoordinateIndependent (fun i : Fin a.r=>W t (p (Fin.castAdd r i))) := by
    simpa only [p,Fin.addCases_left] using a.ind t
  have hT t : CoordinateIndependent (fun i : Fin r=>W t (p (Fin.natAdd a.r i))) := ht t
  obtain ⟨Wo,Woo⟩ := physical_owner_orthonormal_limit W W0 WL
    (fun t i=>centroidRawProfile (Z t (o i))) s H (fun i=>shr _ (og i))
    (fun t i j=>by have P:=gc t i j;grind only)
  have W0i := independent_subframe_of_orthonormal W0 (fun i=>i) (fun _ _ h=>h) Wo Woo
  have b0 := independent_subframe_of_orthonormal W0 b.p b.inj Wo Woo
  have norm D (gd : good D) := physical_raw_inverse_limit_normal W W0 WL o Z s Q
    (fun i=>shr _ (og i)) D (v D) (vL D gd) (fun t i=>xc t D gd i)
  have Pos D (gd : good D) (z : ω D=0) : 0<dot (v D) (v D) := by
    have M := mass D gd
    rw [z,AwgnFieldToolkit.zero_add] at M
    exact centroid_heavy_self_positive _ M
  have ap := Pos _ (ag 0) (az 0)
  have bp := Pos _ (bg 0) (bz 0)
  have tp := Pos _ tg tz
  have bn : dot (v (B 0)) (v (B 1))<0 := by
    have E : v (B 1)=(fun j=>(-cB)*v (B 0) j) := by funext j;rw [rb];grind only
    rw [E,dot_scale_right_real]
    have H := mul_pos cb bp
    grind only
  let e := dot (v (A 0)) (v (A 0))
  let vA := fun j=>v (A 0) j/e
  have E : vA=(fun j=>(1/e)*v (A 0) j) := by
    funext j
    have C := AwgnFieldToolkit.div_mul_cancel (a:=1) (show e≠0 by dsimp [e];grind only)
    have D := AwgnFieldToolkit.div_mul_cancel (a:=v (A 0) j) (show e≠0 by dsimp [e];grind only)
    dsimp [vA]
    grind only
  have ax : 0<dot vA vA := by
    have P := inverse_positive_of_positive e ap
    rw [E,dot_scale_left_real,dot_scale_right_real]
    exact mul_pos P (mul_pos P ap)
  have basis := three_orthogonal_reference_independent (v T) vA (v (B 0)) tp ax bp
    (by rw [E,dot_scale_right_real,dot_comm (v T),ast,AwgnFieldToolkit.mul_zero])
    (by rw [dot_comm];exact bst) (by rw [E,dot_scale_left_real,ab,AwgnFieldToolkit.mul_zero])
  have Fb i : ∃ M:R,0<M ∧ ∀ t,centroidRawProfile (Z t (F i))≤M := by
    have P := limit_add _ _ _ _ (limit_const (1:R)) (coord_size_general_limit _ _ (xl i))
    obtain ⟨M,Mp,b⟩ := dual_global_positive_bound_of_convergence _ _ P
    exact ⟨M,Mp,fun t=>AwgnFieldToolkit.le_trans (realAbs_bounds _).2.2 (b t)⟩
  let Fmax i := Classical.choose (Fb i)
  have live_f i (h : live i) : ∃ j,o i=F j := cover i h.1 h.2.1 h.2.2
  let j (i : Fin n) := fun h : live i=>Classical.choose (live_f i h)
  let mag i := if h : live i then Fmax (j i h) else 0
  let lim i := if h : live i then X (j i h) else (fun _=>0)
  have jid i (h : live i) : o i=F (j i h) := Classical.choose_spec (live_f i h)
  have mag0 i (h : live i) : 0≤mag i := by
    rw [show mag i=Fmax (j i h) by simp only [mag,dite_eq_left h]]
    exact le_of_lt (Classical.choose_spec (Fb _)).1
  have magb t i (h : live i) : centroidRawProfile (Z t (o i))≤mag i := by
    rw [jid i h,show mag i=Fmax (j i h) by simp only [mag,dite_eq_left h]]
    exact (Classical.choose_spec (Fb _)).2 t
  have limZ i (h : live i) k : RealConverges (fun t=>Z t (o i) k) (lim i k) := by
    rw [jid i h,show lim i=X (j i h) by simp only [lim,dite_eq_left h]]
    exact xl _ k
  have wl0 : RealConverges a.weight 0 := by
    have H := a.L_limit
    change RealConverges a.weight a.L at H
    rwa [al] at H
  have pEq t : orthogonalResidual (fun i : Fin a.r=>W t (p (Fin.castAdd r i))) (hA t)
      (coordinates (fun j=>Z t (A j)) (a.alpha t))=a.projected t := by
    apply residual_owner_frame_eq
    funext i
    have H : p (Fin.castAdd r i)=a.p i := by simp only [p,Fin.addCases_left]
    rw [H]
  have divL j : RealConverges (fun t=>a.weight t*a.projected t j) (-((-c)*v T j)) := by
    have H:=a.q_limit j
    change RealConverges (fun t=>a.weight t*a.projected t j) _ at H
    rw [aq j] at H
    simpa only [show -((-c)*v T j)=c*v T j by grind only] using H
  exact physical_one_divergent_pair_singleton_scores W W0 W0i Wo Woo WL Z o good s K H Q S G frame sp A B T
    ag bg tg (fun i=>Ne.symm (ta i)) ba (fun i=>Ne.symm (tb i))
    p pij a.rho pa pt hp hA hT b.p b.inj b.rho b.labels b.ind b0 a.alpha b.alpha a.positive a.mass
    b.positive b.mass a.weight a.budget b.budget (fun t=>compact_weight_positive _ _) wl0 a.budget0 b.budget0
    (fun i=>v (A i)) (fun i=>v (B i)) (v T) cA (-c) ca (by grind only) ap tp bp bn ra a.align a.align_limit
    (norm _ (ag 0)) (norm _ tg) (norm _ (bg 0)) basis F fg fa ft fb X xl Fmax
    (fun i=>le_of_lt (Classical.choose_spec (Fb i)).1) live isB ol mask bc part
    (fun i h=>h.1) (fun i h=>h.2.1) (fun i h=>h.2.2) mag mag0 lim limZ
    (fun i=>vL _ (ag i)) (fun i=>vL _ (bg i)) (vL _ tg) (by simpa only [tz,rawCentroidInverse] using wL _ tg)
    (fun i=>by simpa only [bz,rawCentroidInverse] using wL _ (bg i)) b.inverse_density
    (fun j=>by simpa only [p,Fin.addCases_left,PhysicalPairInitialPacket.projected,PhysicalPairInitialPacket.rawMean] using divL j)
    (fun t=>by
      change dot (a.align t) (orthogonalResidual (fun i : Fin a.r=>W t (p (Fin.castAdd r i))) (hA t)
        (coordinates (fun j=>Z t (A j)) (a.alpha t)))=0
      rw [pEq t]
      exact a.align_orth t) bzero
    (fun t=>(a.external t T tg ta).1) ⟨a.err,a.err0,a.err_limit,fun t=>by
      change realAbs (dot (a.rawMean t) (Z t T)-
        dot (orthogonalResidual (fun i : Fin a.r=>W t (p (Fin.castAdd r i))) (hA t)
          (coordinates (fun j=>Z t (A j)) (a.alpha t))) (Z t T))≤_
      rw [pEq t]
      exact (a.external t T tg ta).2⟩
    a.budget_dom b.budget_dom a.budget_decay b.budget_decay
    (fun t i=>(Classical.choose_spec (Fb i)).2 t) magb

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
