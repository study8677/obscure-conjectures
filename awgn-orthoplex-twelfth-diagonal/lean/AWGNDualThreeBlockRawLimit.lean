import AWGNDualThreeBlockScales
import AWGNDualOwnRowsAssembly
import AWGNStableSecondBalance

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_pos le_of_lt mul_nonneg mul_le_mul_of_nonneg_left div_mul_cancel)

theorem raw_zero_limit_from_eventual_deficit_error
    (U e b : Nat→R) (K : R)
    (el : RealConverges e 0) (bl : RealConverges b 0)
    (e0 : ∀ t,0≤e t) (b0 : ∀ t,0≤b t) (cap : ∀ t,U t≤K)
    (bound : ∃ N,∀ t,N≤t→realAbs (U t)≤e t*(K-U t)+b t) :
    RealConverges U 0 := by
  obtain ⟨N,H⟩ := bound
  have T : RealConverges (fun t=>U (t+N)) 0 := by
    apply raw_score_limit_of_projected K 0
      (convergence_after_common_tail _ _ el N) (convergence_after_common_tail _ _ bl N)
      (fun t=>e0 (t+N)) (fun t=>b0 (t+N)) (fun t=>cap (t+N)) (limit_const 0)
    · intro t
      have E : U (t+N)-(0:R)=U (t+N) := by grind only
      rw [E]
      exact H _ (Nat.le_add_left ..)
  intro ε ep
  obtain ⟨J,HJ⟩ := T ε ep
  refine ⟨J+N,fun t ht=>?_⟩
  have P := HJ (t-N) (by omega)
  simpa only [Nat.sub_add_cancel (show N≤t by omega)] using P

theorem dual_cross_rate_envelope {a : Nat}
    (s lam mu D : Nat→R) (α : Nat→Fin a→R) (k S : R)
    (s0 : ∀ t,0≤s t) (D0 : ∀ t,0≤D t) (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t)
    (ap : ∀ t i,0<α t i) (k0 : 0≤k) (S0 : 0≤S)
    (L : ∀ i,RealConverges (fun t=>(mu t/lam t)*(s t*s t*D t/(α t i*α t i))) 0) :
    ∃ e : Nat→R, (∀ t,0≤e t) ∧ RealConverges e 0 ∧
      ∀ t i,2*k*(mu t*s t*D t)*(S*s t)≤lam t*e t*(α t i*α t i) := by
  let u := fun t i=>(mu t/lam t)*(s t*s t*D t/(α t i*α t i))
  let e := fun t=>(2*k*S)*finSum (u t)
  have u0 t i : 0≤u t i := by
    have J := (dual_positive_quantities_nonzero _ _ (mp t) (lp t)).2.2.2
    have P := inverse_positive_of_positive _ (mul_pos (ap t i) (ap t i))
    have H := mul_nonneg (mul_nonneg (mul_nonneg (s0 t) (s0 t)) (D0 t)) (le_of_lt P)
    unfold u
    exact mul_nonneg (le_of_lt J) (by grind only)
  have C0 : 0≤2*k*S := mul_nonneg (mul_nonneg (by grind only) k0) S0
  have e0 t : 0≤e t := mul_nonneg C0 (AwgnFieldProjection.finSum_nonneg _ (u0 t))
  have uL : RealConverges (fun t=>finSum (u t)) 0 := by
    have T := limit_finSum u (fun _=>0) L
    rwa [AwgnFieldProjection.finSum_zero] at T
  refine ⟨e,e0,dual_scale_const_limit _ _ uL,fun t i=>?_⟩
  have H := mul_nonneg (le_of_lt (lp t)) (le_of_lt (mul_pos (ap t i) (ap t i)))
  have J := mul_le_mul_of_nonneg_left (finite_sum_entry_le _ (u0 t) i) (mul_nonneg C0 H)
  have P := mul_pos (ap t i) (ap t i)
  have T := div_mul_cancel (a:=s t*s t*D t) (show α t i*α t i≠0 by grind only)
  have C := div_mul_cancel (a:=mu t) (show lam t≠0 by have J:=lp t;grind only)
  dsimp [u,e] at *
  grind only

set_option maxHeartbeats 4500000 in
/-- The moving block estimates imply convergence of the unprojected receiver
score. The three row collections may be empty, and their relative scales
need not converge. -/
theorem exact_dual_three_block_raw_score_limit {a b ra rb rf d : Nat}
    (W : Nat→Fin ((ra+rb)+rf)→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin b→Fin d→R) (Z : Nat→Fin d→R)
    (oa : Fin ra→Fin a) (ob : Fin rb→Fin b)
    (α θ : Nat→Fin a→R) (β γ : Nat→Fin b→R)
    (s w u lam mu D PA PB LA LB pA pB eT : Nat→R) (N : Nat→Fin ((ra+rb)+rf)→R)
    (X : Nat→Fin d→R) (bH bF : Nat→Fin ((ra+rb)+rf)→R)
    (K S H G F c k M q g0 : R)
    (S0 : 0≤S) (Hp : 0<H) (G0 : 0≤G) (Fp : 0<F) (cp : 0<c)
    (k0 : 0≤k) (M0 : 0≤M) (qp : 0<q) (gp : 0<g0)
    (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t) (one : ∀ t,lam t+mu t=1)
    (D0 : ∀ t,0≤D t) (pa : ∀ t,0<PA t) (pb : ∀ t,0<PB t)
    (lap : ∀ t,0<LA t) (lbp : ∀ t,0<LB t)
    (αp : ∀ t i,0<α t i) (βp : ∀ t i,0<β t i)
    (αm : ∀ t,finSum (α t)=1) (βm : ∀ t,finSum (β t)=1)
    (θ0 : ∀ t i,0≤θ t i) (γ0 : ∀ t i,0≤γ t i)
    (sum : ∀ t,finSum (θ t)+finSum (γ t)=1)
    (domA : ∀ t i,lam t*α t i≤2*θ t i) (domB : ∀ t i,mu t*β t i≤2*γ t i)
    (sL : RealConverges s 0) (wL : RealConverges w 0) (uL : RealConverges u 0)
    (aL : RealConverges (fun t=>s t*PA t) 0) (bL : RealConverges (fun t=>s t*PB t) 0)
    (al : RealConverges (fun t=>s t*s t*LA t*PA t) 0)
    (bl : RealConverges (fun t=>s t*s t*LB t*PB t) 0)
    (invA : RealConverges (fun t=>1/(w t*PA t)) 0)
    (invB : RealConverges (fun t=>1/(u t*PB t)) 0)
    (sw : RealConverges (fun t=>s t/w t) 0) (su : RealConverges (fun t=>s t/u t) 0)
    (atL : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (btL : ∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0)
    (rl : RealConverges (fun t=>w t*(mu t/lam t)/u t) q)
    (dl : RealConverges (fun t=>w t*u t*D t) g0)
    (pA0 : ∀ t,0≤pA t) (pB0 : ∀ t,0≤pB t) (et0 : ∀ t,0≤eT t)
    (pAL : RealConverges pA 0) (pBL : RealConverges pB 0) (etL : RealConverges eT 0)
    (Np : ∀ t i,0≤N t i)
    (NA : ∀ t i,N t (triA i)≤LA t*α t (oa i))
    (NB : ∀ t i,N t (triB i)≤LB t*β t (ob i))
    (MA : ∀ t i,α t (oa i)*N t (triA i)≤PA t)
    (MB : ∀ t i,β t (ob i)*N t (triB i)≤PB t)
    (NF : ∀ t i,N t (triF i)≤F)
    (small : c*(((ra+rb)+rf:Nat):R)≤1/2)
    (gc : ∃ J,∀ t,J≤t→∀ i j,realAbs (axisDefect (W t) i j)≤c)
    (coarse : ∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t i*N t j)
    (AB : ∀ t i j,realAbs (axisDefect (W t) (triA i) (triB j))*(α t (oa i)*β t (ob j))≤G*(s t*s t)*D t)
    (BA : ∀ t i j,realAbs (axisDefect (W t) (triB j) (triA i))*(α t (oa i)*β t (ob j))≤G*(s t*s t)*D t)
    (rhsA : ∀ t i,realAbs (bH t (triA i))≤k*((mu t*s t*D t)/α t (oa i)))
    (rhsB : ∀ t i,realAbs (bH t (triB i))≤k*((lam t*s t*D t)/β t (ob i)))
    (rhsF : ∀ t i,bH t (triF i)=0)
    (free : ∀ t i,realAbs (bF t i)≤eT t)
    (split : ∀ t i,dot (W t i) (X t)=bH t i+bF t i)
    (zero : ∀ t,orthogonalResidual (W t) (hW t) (X t)=(fun _=>0))
    (Aup : ∀ t i,dot (A t i) (Z t)≤K) (Bup : ∀ t i,dot (B t i) (Z t)≤K)
    (Aax : ∀ t i,realAbs (dot (Z t) (W t (triA i)))≤(S*s t)*(K-dot (A t (oa i)) (Z t)))
    (Bax : ∀ t i,realAbs (dot (Z t) (W t (triB i)))≤(S*s t)*(K-dot (B t (ob i)) (Z t)))
    (Fax : ∀ t i,realAbs (dot (Z t) (W t (triF i)))≤M*s t)
    (Max : ∀ t i,realAbs (dot (Z t) (W t i))≤M)
    (own : ∀ t,realAbs ((dot (coordinates (A t) (θ t)) (Z t)+dot (coordinates (B t) (γ t)) (Z t))-dot (X t) (Z t))≤
      pA t*lam t*(K-dot (coordinates (A t) (α t)) (Z t))+pB t*mu t*(K-dot (coordinates (B t) (β t)) (Z t))) :
    RealConverges (fun t=>dot (coordinates (A t) (θ t)) (Z t)+dot (coordinates (B t) (γ t)) (Z t)) 0 := by
  let r := fun t=>mu t/lam t
  have rp t := (dual_positive_quantities_nonzero _ _ (mp t) (lp t)).2.2.2
  have wn t : w t≠0 := by have H:=wp t;grind only
  have un t : u t≠0 := by have H:=up t;grind only
  have rn t : r t≠0 := by have H:=rp t;grind only
  have an t i : α t i≠0 := by have H:=αp t i;grind only
  have bn t i : β t i≠0 := by have H:=βp t i;grind only
  -- The separate crossed limits do not require either finite row family to be inhabited.
  have crossA i := (corrected_dual_ratio_cross_room s w u r (fun t=>α t i) (fun _=>1) D q g0 qp
    wn un rn (fun t=>an t i) (fun _=>by grind only) rl dl (atL i)
    (by simpa only [Lean.Grind.Semiring.mul_one] using su)).1
  have crossB i := (corrected_dual_ratio_cross_room s w u r (fun _=>1) (fun t=>β t i) D q g0 qp
    wn un rn (fun _=>by grind only) (fun t=>bn t i) rl dl
    (by simpa only [Lean.Grind.Semiring.mul_one] using sw) (btL i)).2
  obtain ⟨fa,fb,fs⟩ := dual_three_block_free_scale_limits s w u lam mu D PA PB LA LB q g0 qp
    wp up lp mp one pa pb sL wL uL aL bL al bl invA invB sw su rl dl
  have pos : ∃ J,∀ t,J≤t→0<D t := by
    obtain ⟨J,Y⟩ := limit_strict_positive_eventually dl gp
    refine ⟨J,fun t ht=>?_⟩
    have H := Y t ht
    have P := le_of_lt (mul_pos (wp t) (up t))
    by_cases e : 0<D t
    · exact e
    · have Y := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (show D t≤0 by grind only) P
      grind only
  let h := fun t=>H*(s t*s t)
  let g := fun t=>G*(s t*s t)*D t
  let Ma := fun t=>mu t*s t*D t
  let Mb := fun t=>lam t*s t*D t
  let Mf := fun t=>(1/c)*h t*F*(Ma t*LA t+Mb t*LB t)
  obtain ⟨mfl,J,room⟩ := dual_three_block_scales_eventual s lam mu D PA PB LA LB α β H G F c Hp Fp cp G0
    sp lp mp pos lap lbp αp βp sL al bl crossA crossB fa fb fs
  obtain ⟨eA,ea0,eal,era⟩ := dual_cross_rate_envelope s lam mu D α k S (fun t=>le_of_lt (sp t)) D0 lp mp αp k0 S0 crossA
  have crossB' i : RealConverges (fun t=>(lam t/mu t)*(s t*s t*D t/(β t i*β t i))) 0 := by
    have B := crossB i
    have E : (fun t=>(s t*s t*D t/(β t i*β t i))/r t)=
        (fun t=>(lam t/mu t)*(s t*s t*D t/(β t i*β t i))) := by
      funext t
      have A:=div_mul_cancel (a:=lam t) (show mu t≠0 by have J:=mp t;grind only)
      have B:=div_mul_cancel (a:=mu t) (show lam t≠0 by have J:=lp t;grind only)
      have C:=div_mul_cancel (a:=s t*s t*D t/(β t i*β t i)) (rn t)
      dsimp [r] at *
      have Q := congrArg (fun x:R=>x*(lam t/mu t)) C
      grind only
    rwa [←E]
  obtain ⟨eB,eb0,ebl,erb⟩ := dual_cross_rate_envelope s mu lam D β k S (fun t=>le_of_lt (sp t)) D0 mp lp βp k0 S0 crossB'
  let E := fun t=>2*((ra:R)*eA t+(rb:R)*eB t+pA t+pB t)
  let L := fun t=>(rf:R)*(2*k*Mf t*(M*s t))+(((ra+rb)+rf:Nat):R)*2*eT t*M
  have El : RealConverges E 0 := by
    have T := limit_add _ _ _ _ (dual_scale_const_limit _ (ra:R) eal) (dual_scale_const_limit _ (rb:R) ebl)
    have Q := limit_add _ _ _ _ (limit_add _ _ _ _ T pAL) pBL
    simp only [AwgnFieldToolkit.zero_add] at Q
    exact dual_scale_const_limit _ 2 Q
  have Ll : RealConverges L 0 := by
    have Q := limit_add _ _ _ _ (dual_scale_const_limit _ ((rf:R)*2*k*M) mfl)
      (dual_scale_const_limit _ ((((ra+rb)+rf:Nat):R)*2*M) etL)
    rw [AwgnFieldToolkit.zero_add] at Q
    have A : (fun t=>(rf:R)*2*k*M*(Mf t*s t)+(((ra+rb)+rf:Nat):R)*2*M*eT t)=L := by
      funext t;dsimp [L];grind only
    rwa [A] at Q
  have E0 t : 0≤E t := by
    have a := mul_nonneg (nat_real_nonnegative ra) (ea0 t)
    have b := mul_nonneg (nat_real_nonnegative rb) (eb0 t)
    have p := pA0 t
    have q := pB0 t
    dsimp [E]
    grind only
  have L0 t : 0≤L t := by
    have J := mul_nonneg (mul_nonneg (le_of_lt (inverse_positive_of_positive _ cp))
      (show 0≤h t from le_of_lt (mul_pos Hp (mul_pos (sp t) (sp t))))) (le_of_lt Fp)
    have a := mul_nonneg (mul_nonneg (le_of_lt (mp t)) (le_of_lt (sp t))) (D0 t)
    have b := mul_nonneg (mul_nonneg (le_of_lt (lp t)) (le_of_lt (sp t))) (D0 t)
    have a' := mul_nonneg a (le_of_lt (lap t))
    have b' := mul_nonneg b (le_of_lt (lbp t))
    have mf : 0≤Mf t := mul_nonneg J (show 0≤Ma t*LA t+Mb t*LB t by grind only)
    have f := mul_nonneg (nat_real_nonnegative rf)
      (mul_nonneg (mul_nonneg (mul_nonneg (by grind only : 0≤(2:R)) k0) mf) (mul_nonneg M0 (le_of_lt (sp t))))
    have z := mul_nonneg (mul_nonneg (mul_nonneg (nat_real_nonnegative ((ra+rb)+rf)) (by grind only : 0≤(2:R)))
      (et0 t)) M0
    dsimp only [L]
    grind only
  apply raw_zero_limit_from_eventual_deficit_error _ E L K El Ll E0 L0
  · intro t
    have charge {j : Nat} (Y : Fin j→Fin d→R) (v : Fin j→R)
        (v0 : ∀ i,0≤v i) (cap : ∀ i,dot (Y i) (Z t)≤K) :
        dot (coordinates Y v) (Z t)≤K*finSum v := by
      rw [dot_comm,AwgnFieldProjection.dot_coordinates,←AwgnFieldProjection.finSum_scale]
      apply AwgnFieldProjection.finSum_le
      intro i
      have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (cap i) (v0 i)
      rw [dot_comm (Z t)]
      grind only
    have T := charge (A t) (θ t) (θ0 t) (Aup t)
    have U := charge (B t) (γ t) (γ0 t) (Bup t)
    calc
      _≤K*finSum (θ t)+K*finSum (γ t) := by grind only
      _=K*(finSum (θ t)+finSum (γ t)) := by grind only
      _=K := by rw [sum];grind only
  · obtain ⟨J2,all⟩ := gc
    refine ⟨J+J2,fun t ht=>?_⟩
    obtain ⟨map,mbp,mfp,gp',aa,bb,ab,ba,af,bf,fa,fb,ff⟩ := room t (by omega)
    have z x Hx := three_block_rescaled_gram_solve
      (fun i=>α t (oa i)) (fun i=>β t (ob i)) (N t) x (bH t) (axisDefect (W t))
      (Ma t) (Mb t) (Mf t) (LA t) (LB t) (PA t) (PB t) F (h t) (g t) c k
      (fun i=>αp t _) (fun i=>βp t _) (Np t) map mbp mfp (le_of_lt Fp)
      (mul_nonneg (le_of_lt Hp) (le_of_lt (mul_pos (sp t) (sp t)))) gp' (le_of_lt cp) k0 small
      (NA t) (NB t) (MA t) (MB t) (NF t) (coarse t) (AB t) (BA t)
      aa bb (fun j=>ab (ob j)) (fun i=>ba (oa i)) af bf fa fb ff (rhsA t) (rhsB t)
      (fun i=>by rw [rhsF,show realAbs (0:R)=0 by unfold realAbs;split <;> grind only]
                 exact mul_nonneg k0 (le_of_lt mfp)) Hx
    have bound := dual_projected_zero_receiver_bound (W t) (hW t) (A t) (B t) (θ t) (α t) (γ t) (β t)
      oa ob (X t) (Z t) (bH t) (bF t) (split t)
      K (S*s t) (lam t) (mu t) (pA t) (pB t) k (Ma t) (Mb t) (Mf t) (eA t) (eB t) (eT t) M (M*s t) c
      (le_of_lt (lp t)) (le_of_lt (mp t)) (mul_nonneg S0 (le_of_lt (sp t))) k0 (le_of_lt mfp)
      (pA0 t) (pB0 t) (ea0 t) (eb0 t) (le_of_lt cp) (et0 t) (mul_nonneg M0 (le_of_lt (sp t)))
      (αp t) (αm t) (βp t) (βm t) (sum t) (Aup t) (Bup t) (Aax t) (Bax t) (Fax t) (Max t)
      small (all t (by omega)) (free t) z (era t) (erb t) (domA t) (domB t) (zero t) (own t)
    let U := dot (coordinates (A t) (θ t)) (Z t)+dot (coordinates (B t) (γ t)) (Z t)
    have H : E t*(K-U)+(rf:R)*(2*k*Mf t*(M*s t))+(((ra+rb)+rf:Nat):R)*2*eT t*M =
        E t*(K-U)+L t := by unfold L;grind only
    change realAbs U≤E t*(K-U)+L t
    rwa [←H]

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
