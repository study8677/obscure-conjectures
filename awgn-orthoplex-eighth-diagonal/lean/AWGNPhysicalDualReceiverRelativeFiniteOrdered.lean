import AWGNDualThreeBlockRelativeFiniteTail
import AWGNDualThreeBlockRelativeTail
import AWGNDualOwnRowsAssemblyRelative
import AWGNDualThreeBlockRawLimit
import AWGNDualPhysicalBounds
import AWGNPhysicalScaledOwnRowCharge
import AWGNPhysicalFreeOwnerCharge

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_pos le_of_lt mul_nonneg le_trans mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel)

private theorem dual_abs_sum_bound (x y a b : R) (A : realAbs x≤a) (B : realAbs y≤b) :
    realAbs (x+y)≤a+b := by
  have P := realAbs_bounds x
  have Q := realAbs_bounds y
  unfold realAbs
  split <;> grind only

set_option maxHeartbeats 3500000 in
/-- Relative physical receiver score after balancing, with the rows already
ordered by their owners. Only the bounded finite-owner profiles and a
bounded receiver profile are needed; no rate of their convergence is used. -/
theorem physical_dual_balanced_receiver_relative_finite_ordered {m a b ra rb rf d : Nat}
    (W : Nat→Fin ((ra+rb)+rf)→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin ((ra+rb)+rf)→CentroidBlock m)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m) (C : CentroidBlock m)
    (oa : Fin ra→Fin a) (ob : Fin rb→Fin b)
    (ha : ∀ t,CoordinateIndependent (fun i : Fin ra=>W t (triA i)))
    (hb : ∀ t,CoordinateIndependent (fun i : Fin rb=>W t (triB i)))
    (owna : ∀ i,o (triA i)=A (oa i)) (ownb : ∀ j,o (triB j)=B (ob j))
    (good : CentroidBlock m→Prop) (og : ∀ i,good (o i)) (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (cg : good C)
    (ab : ∀ i j,A i≠B j) (ac : ∀ i,A i≠C) (bc : ∀ j,B j≠C)
    (α θ : Nat→Fin a→R) (β γ : Nat→Fin b→R)
    (s w u lam mu LA LB : Nat→R)
    (K S H Q G F M q g0 ia ib : R)
    (S0 : 0≤S) (Hp : 0<H) (Q0 : 0≤Q) (G0 : 0≤G) (Fp : 0<F) (M0 : 0≤M) (qp : 0<q) (gp : 0<g0)
    (sp : ∀ t,0<s t) (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t) (one : ∀ t,lam t+mu t=1)
    (lap : ∀ t,0<LA t) (lbp : ∀ t,0<LB t)
    (αp : ∀ t i,0<α t i) (βp : ∀ t i,0<β t i)
    (αm : ∀ t,finSum (α t)=1) (βm : ∀ t,finSum (β t)=1)
    (θ0 : ∀ t i,0≤θ t i) (γ0 : ∀ t i,0≤γ t i)
    (sum : ∀ t,finSum (θ t)+finSum (γ t)=1)
    (domA : ∀ t i,lam t*α t i≤2*θ t i ∧ θ t i≤2*lam t*α t i)
    (domB : ∀ t i,mu t*β t i≤2*γ t i ∧ γ t i≤2*mu t*β t i)
    (sL : RealConverges s 0) (wL : RealConverges w 0) (uL : RealConverges u 0)
    (atL : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (btL : ∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0)
    (rl : RealConverges (fun t=>w t*(mu t/lam t)/u t) q) :
    let N := fun t D=>centroidRawProfile (Z t D)
    let X := fun t i=>Z t (A i)
    let Y := fun t j=>Z t (B j)
    let U := fun t=>Z t C
    let D := fun t=>K-dot (coordinates (X t) (α t)) (coordinates (Y t) (β t))
    let PA := fun t=>finSum (fun i=>α t i*N t (A i))
    let PB := fun t=>finSum (fun i=>β t i*N t (B i))
    RealConverges (fun t=>w t*u t*D t) g0 →
    (∀ j,good j→RealConverges (fun t=>s t*N t j) 0) →
    RealConverges (fun t=>s t*s t*LA t*PA t) 0 →
    RealConverges (fun t=>s t*s t*LB t*PB t) 0 →
    RealConverges (fun t=>1/(w t*PA t)) ia →
    RealConverges (fun t=>1/(u t*PB t)) ib →
    (∀ t i,N t (A i)≤LA t*α t i) → (∀ t i,N t (B i)≤LB t*β t i) →
    (∀ t i,N t (o (triF i))≤F) → (∀ t,N t C≤F) →
    (∀ t i,realAbs (dot (U t) (W t i))≤M) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) →
    (∀ t j,good j→∀ i,realAbs (dot (Z t j) (W t i))≤(Q*s t)*N t j*N t (o i)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>N t (o i)*N t (o i))≤1/2) →
    (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (Z t (o i)) (Z t (o j)))) →
    (∀ t i j,good j→o i≠j→realAbs (dot (W t i) (Z t j))≤(S*s t)*(K-dot (Z t (o i)) (Z t j))) →
    (∀ t i j,good i→good j→i≠j→dot (Z t i) (Z t j)≤K) →
    let Zm := fun t j=>coordinates (X t) (θ t) j+coordinates (Y t) (γ t) j
    RelativeScoreTail
      (fun t=>dot (coordinates (X t) (θ t)) (U t)+dot (coordinates (Y t) (γ t)) (U t))
      (fun t=>dot (orthogonalResidual (W t) (hW t) (Zm t)) (orthogonalResidual (W t) (hW t) (U t))) K := by
  intro N X Y U D PA PB dl shr al bl invA invB NA NB NF CF MU gc xc sm gs xs cap Zm
  have s0 t := le_of_lt (sp t)
  have l0 t := le_of_lt (lp t)
  have m0 t := le_of_lt (mp t)
  have α0 t i := le_of_lt (αp t i)
  have β0 t i := le_of_lt (βp t i)
  have N1 t j : 1≤N t j := site_profile_ge_one (fun _ : Fin 1=>Z t j) 0
  have n0 t j : 0≤N t j := by have H:=N1 t j;grind only
  have tab t i j : dot (X t i) (Y t j)≤K := cap t _ _ (ag i) (bg j) (ab i j)
  have tba t j i : dot (Y t j) (X t i)≤K := by rw [dot_comm];exact tab t i j
  have UPA := dual_convex_profile_bounds α (fun t i=>N t (A i)) s (fun t i=>N1 t _) α0 αm s0 (fun i=>shr _ (ag i))
  have UPB := dual_convex_profile_bounds β (fun t i=>N t (B i)) s (fun t i=>N1 t _) β0 βm s0 (fun i=>shr _ (bg i))
  have PA1 t : 1≤PA t := UPA.1 t
  have PB1 t : 1≤PB t := UPB.1 t
  have ppa t : 0<PA t := by have T:=PA1 t;grind only
  have ppb t : 0<PB t := by have T:=PB1 t;grind only
  have sw := dual_pair_macro_s_rate (i:= (Classical.choice (show Nonempty (Fin a) from by
    by_cases H : a=0
    · subst a;have T:=αm 0;rw [AwgnFieldProjection.finSum_zero_size] at T;exfalso;grind only
    · exact ⟨⟨0,by omega⟩⟩))) s w α s0 wp (fun t=>αp t _) (fun t=>UPA.2.1 t _) (atL _)
  have su := dual_pair_macro_s_rate (i:= (Classical.choice (show Nonempty (Fin b) from by
    by_cases H : b=0
    · subst b;have T:=βm 0;rw [AwgnFieldProjection.finSum_zero_size] at T;exfalso;grind only
    · exact ⟨⟨0,by omega⟩⟩))) s u β s0 up (fun t=>βp t _) (fun t=>UPB.2.1 t _) (btL _)
  let Ea := fun t=>coordinates (X t) (θ t)
  let Eb := fun t=>coordinates (Y t) (γ t)
  let P := fun t=>orthogonalResidual (fun i : Fin ra=>W t (triA i)) (ha t) (Ea t)
  let Rb := fun t=>orthogonalResidual (fun i : Fin rb=>W t (triB i)) (hb t) (Eb t)
  let V := fun t j=>P t j+Rb t j
  let bH : Nat→Fin ((ra+rb)+rf)→R := fun t=>Fin.addCases (Fin.addCases
    (fun i=>dot (W t (triA i)) (Rb t)) (fun i=>dot (W t (triB i)) (P t))) (fun _=>0)
  let bF : Nat→Fin ((ra+rb)+rf)→R := fun t=>Fin.addCases (fun _=>0) (fun i=>dot (W t (triF i)) (V t))
  have aV t := dual_own_rows_assembly_relative (W t) (hW t) (ha t) (hb t) (Ea t) (Eb t)
  have ai (i j : Fin ra) (e : (triA (b:=rb) (f:=rf) i) = triA j) : i=j :=
    Fin.ext (congrArg (fun j : Fin ((ra+rb)+rf)=>j.val) e)
  have bi (i j : Fin rb) (e : (triB (a:=ra) (f:=rf) i) = triB j) : i=j := by
    apply Fin.ext
    have J := congrArg (fun j : Fin ((ra+rb)+rf)=>j.val) e
    change ra+i.val=ra+j.val at J
    omega
  have chA t := physical_scaled_own_row_charge (W t) (Z t) o triA ai (ha t) A oa owna good og ag
    (α t) (θ t) K (s t) H Q S G (2*lam t) (LA t)
    (s0 t) (le_of_lt Hp) Q0 S0 G0 (by have h:=l0 t;grind only) (le_of_lt (lap t)) (α0 t) (αm t)
    (θ0 t) (fun i=>(domA t i).2) (NA t) (gc t) (fun i=>xc t _ (ag i)) (sm t) (gs t) (xs t)
    (fun D dg no i=>cap t _ _ (ag i) dg (Ne.symm (no i)))
  have chB t := physical_scaled_own_row_charge (W t) (Z t) o triB bi (hb t) B ob ownb good og bg
    (β t) (γ t) K (s t) H Q S G (2*mu t) (LB t)
    (s0 t) (le_of_lt Hp) Q0 S0 G0 (by have h:=m0 t;grind only) (le_of_lt (lbp t)) (β0 t) (βm t)
    (γ0 t) (fun i=>(domB t i).2) (NB t) (gc t) (fun i=>xc t _ (bg i)) (sm t) (gs t) (xs t)
    (fun D dg no i=>cap t _ _ (bg i) dg (Ne.symm (no i)))
  let ca := fun t=>4*Q*S*(ra:R)*(s t*s t*LA t*PA t)
  let cb := fun t=>4*Q*S*(rb:R)*(s t*s t*LB t*PB t)
  let ka := fun t=>2*S+4*Q*G*(ra:R)*(s t*s t*LA t*PA t)
  let kb := fun t=>2*S+4*Q*G*(rb:R)*(s t*s t*LB t*PB t)
  have kal : RealConverges ka (2*S) := by
    simpa only [AwgnFieldToolkit.add_zero] using limit_add _ _ _ _ (limit_const (2*S)) (dual_scale_const_limit _ _ al)
  have kbl : RealConverges kb (2*S) := by
    simpa only [AwgnFieldToolkit.add_zero] using limit_add _ _ _ _ (limit_const (2*S)) (dual_scale_const_limit _ _ bl)
  obtain ⟨kA,kAp,kAB⟩ := dual_global_positive_bound_of_convergence ka _ kal
  obtain ⟨kB,kBp,kBB⟩ := dual_global_positive_bound_of_convergence kb _ kbl
  let k := kA+kB
  have k0 : 0≤k := by dsimp [k];grind only
  have kAb t : ka t≤k := by have J:=kAB t;have T:=realAbs_bounds (ka t);dsimp [k];grind only
  have kBb t : kb t≤k := by have J:=kBB t;have T:=realAbs_bounds (kb t);dsimp [k];grind only
  have capD t := dual_cross_deficit_entry_budget (X t) (Y t) (α t) (β t) K (α0 t) (β0 t) (αm t) (βm t) (tab t)
  have D0 t : 0≤D t := (capD t).1
  have rhsHeavyA t i : realAbs (bH t (triA i))≤k*((mu t*s t*D t)/α t (oa i)) := by
    have rel : bH t (triA i)=dot (W t (triA i)) (Rb t) := by simp [bH,triA]
    rw [rel]
    have T := (chB t).2 (triA i) (fun j=>by rw [owna];exact ab _ j)
    rw [owna] at T
    change realAbs (dot (W t (triA i)) (Rb t))≤_ at T
    have U := dual_cross_marginal_budget (X t) (Y t) (α t) (β t) K (α0 t) (β0 t) (αm t) (βm t) (tab t) (oa i)
    have E : 0≤K-dot (X t (oa i)) (coordinates (Y t) (β t)) := by
      have L := centroid_dot_cap (Y t) (β t) (X t (oa i)) K (βm t) (β0 t) (fun j=>tba t j (oa i))
      rw [dot_comm] at L
      grind only
    have C := mul_le_mul_of_nonneg_left (kBb t) (mul_nonneg (mul_nonneg (m0 t) (s0 t)) E)
    have T' : realAbs (dot (W t (triA i)) (Rb t))≤2*mu t*s t*(S+G*s t*s t*(2*(Q*PB t))*LB t*(rb:R))*
        (K-dot (coordinates (Y t) (β t)) (X t (oa i))) := T
    rw [dot_comm (coordinates (Y t) (β t))] at T'
    have C' : realAbs (dot (W t (triA i)) (Rb t))≤k*mu t*s t*(K-dot (X t (oa i)) (coordinates (Y t) (β t))) :=
      calc
        _≤_ := T'
        _=(mu t*s t*(K-dot (X t (oa i)) (coordinates (Y t) (β t))))*kb t := by dsimp [kb];grind only
        _≤(mu t*s t*(K-dot (X t (oa i)) (coordinates (Y t) (β t))))*k := C
        _=_ := by grind only
    apply positive_scale_le_cancel (αp t (oa i))
    have G := mul_le_mul_of_nonneg_left U (mul_nonneg (mul_nonneg k0 (m0 t)) (s0 t))
    have Z := mul_le_mul_of_nonneg_left C' (α0 t (oa i))
    have Q := div_mul_cancel (a:=mu t*s t*D t) (show α t (oa i)≠0 by have J:=αp t (oa i);grind only)
    have G' : k*mu t*s t*(α t (oa i)*(K-dot (X t (oa i)) (coordinates (Y t) (β t))))≤k*mu t*s t*D t := G
    calc
      _≤_ := Z
      _=_ := by grind only
      _≤_ := G'
      _=_ := by have J := congrArg (fun x:R=>k*x) Q;grind only
  have rhsHeavyB t j : realAbs (bH t (triB j))≤k*((lam t*s t*D t)/β t (ob j)) := by
    have rel : bH t (triB j)=dot (W t (triB j)) (P t) := by simp [bH,triB]
    rw [rel]
    have T := (chA t).2 (triB j) (fun i=>by rw [ownb];exact Ne.symm (ab i _))
    rw [ownb] at T
    change realAbs (dot (W t (triB j)) (P t))≤_ at T
    have U := dual_cross_marginal_budget (Y t) (X t) (β t) (α t) K (β0 t) (α0 t) (βm t) (αm t) (tba t) (ob j)
    rw [dot_comm (coordinates (Y t) (β t))] at U
    have E : 0≤K-dot (Y t (ob j)) (coordinates (X t) (α t)) := by
      have L := centroid_dot_cap (X t) (α t) (Y t (ob j)) K (αm t) (α0 t) (fun i=>tab t i (ob j))
      rw [dot_comm] at L
      grind only
    have C := mul_le_mul_of_nonneg_left (kAb t) (mul_nonneg (mul_nonneg (l0 t) (s0 t)) E)
    have T' : realAbs (dot (W t (triB j)) (P t))≤2*lam t*s t*(S+G*s t*s t*(2*(Q*PA t))*LA t*(ra:R))*
        (K-dot (coordinates (X t) (α t)) (Y t (ob j))) := T
    rw [dot_comm (coordinates (X t) (α t))] at T'
    have C' : realAbs (dot (W t (triB j)) (P t))≤k*lam t*s t*(K-dot (Y t (ob j)) (coordinates (X t) (α t))) :=
      calc
        _≤_ := T'
        _=(lam t*s t*(K-dot (Y t (ob j)) (coordinates (X t) (α t))))*ka t := by dsimp [ka];grind only
        _≤(lam t*s t*(K-dot (Y t (ob j)) (coordinates (X t) (α t))))*k := C
        _=_ := by grind only
    apply positive_scale_le_cancel (βp t (ob j))
    have G := mul_le_mul_of_nonneg_left U (mul_nonneg (mul_nonneg k0 (l0 t)) (s0 t))
    have Z := mul_le_mul_of_nonneg_left C' (β0 t (ob j))
    have Q := div_mul_cancel (a:=lam t*s t*D t) (show β t (ob j)≠0 by have J:=βp t (ob j);grind only)
    have G' : k*lam t*s t*(β t (ob j)*(K-dot (Y t (ob j)) (coordinates (X t) (α t))))≤k*lam t*s t*D t := G
    calc
      _≤_ := Z
      _=_ := by grind only
      _≤_ := G'
      _=_ := by have J := congrArg (fun x:R=>k*x) Q;grind only
  have nF0 := le_of_lt Fp
  let eT := fun t=>4*Q*F*(s t*PA t+s t*PB t)
  have eTL := dual_scale_const_limit _ (4*Q*F) (show RealConverges (fun t=>s t*PA t+s t*PB t) 0 by
    simpa only [AwgnFieldToolkit.zero_add] using limit_add _ _ _ _ UPA.2.2.2 UPB.2.2.2)
  have eT0 t : 0≤eT t := by
    have A := mul_nonneg (s0 t) (le_of_lt (ppa t))
    have B := mul_nonneg (s0 t) (le_of_lt (ppb t))
    exact mul_nonneg (mul_nonneg (mul_nonneg (by grind only) Q0) nF0) (by grind only)
  have addDot (z x y : Fin d→R) : dot z (fun j=>x j+y j)=dot z x+dot z y := by
    rw [dot_comm z,dot_add_left_real,dot_comm x,dot_comm y]
  have freeRhs t i : realAbs (bF t i)≤eT t := by
    have each {P : Fin ((ra+rb)+rf)→Prop}
        (A : ∀ i,P (triA i)) (B : ∀ i,P (triB i)) (F : ∀ i,P (triF i)) : ∀ i,P i := by
      intro i
      refine Fin.addCases (m:=ra+rb) (n:=rf) (fun j=>?_) F i
      exact Fin.addCases (m:=ra) (n:=rb) A B j
    refine each (P:=fun j=>realAbs (bF t j)≤eT t) ?_ ?_ ?_ i
    · intro j
      change realAbs (bF t (triA j))≤_
      simp only [bF,triA,Fin.addCases_left,show realAbs (0:R)=0 by unfold realAbs;split <;> grind only]
      exact eT0 t
    · intro j
      change realAbs (bF t (triB j))≤_
      simp only [bF,triB,Fin.addCases_left,show realAbs (0:R)=0 by unfold realAbs;split <;> grind only]
      exact eT0 t
    · intro j
      change realAbs (bF t (triF j))≤_
      simp only [bF,triF,Fin.addCases_right]
      have noA (i : Fin ra) : (triF (a:=ra) (b:=rb) j)≠triA i := by
        intro E
        have L := congrArg (fun j : Fin ((ra+rb)+rf)=>j.val) E
        change ra+rb+j.val=i.val at L
        have T:=i.isLt
        omega
      have noB (i : Fin rb) : (triF (a:=ra) (b:=rb) j)≠triB i := by
        intro E
        have L := congrArg (fun j : Fin ((ra+rb)+rf)=>j.val) E
        change ra+rb+j.val=ra+i.val at L
        have T:=i.isLt
        omega
      have A' := physical_free_owner_charge (W t) (hW t) (Z t) o triA ai (ha t) A (α t) (θ t)
        (triF j) noA (s t) H Q (2*lam t) (s0 t) (le_of_lt Hp) Q0 (by have H:=l0 t;grind only)
        (α0 t) (θ0 t) (fun i=>(domA t i).2) (gc t) (fun i=>xc t _ (ag i)) (sm t)
      have B' := physical_free_owner_charge (W t) (hW t) (Z t) o triB bi (hb t) B (β t) (γ t)
        (triF j) noB (s t) H Q (2*mu t) (s0 t) (le_of_lt Hp) Q0 (by have H:=m0 t;grind only)
        (β0 t) (γ0 t) (fun i=>(domB t i).2) (gc t) (fun i=>xc t _ (bg i)) (sm t)
      change realAbs (dot (W t (triF j)) (P t))≤2*(2*lam t*Q*s t*PA t)*N t (o (triF j)) at A'
      change realAbs (dot (W t (triF j)) (Rb t))≤2*(2*mu t*Q*s t*PB t)*N t (o (triF j)) at B'
      have l1 : lam t≤1 := by have L:=one t;have M:=mp t;grind only
      have m1 : mu t≤1 := by have L:=one t;have M:=lp t;grind only
      have P0 := mul_nonneg (s0 t) (le_of_lt (ppa t))
      have B0 := mul_nonneg (s0 t) (le_of_lt (ppb t))
      have J := mul_le_mul_of_nonneg_right l1 (n0 t (o (triF j)))
      have L := mul_le_mul_of_nonneg_right m1 (n0 t (o (triF j)))
      have J' : lam t*N t (o (triF j))≤F := le_trans (by grind only : _≤N t (o (triF j))) (NF t j)
      have L' : mu t*N t (o (triF j))≤F := le_trans (by grind only : _≤N t (o (triF j))) (NF t j)
      have A'' := mul_le_mul_of_nonneg_left J' (mul_nonneg (mul_nonneg (by grind only : 0≤(4:R)) Q0) P0)
      have B'' := mul_le_mul_of_nonneg_left L' (mul_nonneg (mul_nonneg (by grind only : 0≤(4:R)) Q0) B0)
      unfold V
      rw [addDot]
      exact le_trans (dual_abs_sum_bound _ _ _ _ A' B') (by
        calc
          _=4*Q*(s t*PA t)*(lam t*N t (o (triF j)))+4*Q*(s t*PB t)*(mu t*N t (o (triF j))) := by grind only
          _≤4*Q*(s t*PA t)*F+4*Q*(s t*PB t)*F := by grind only
          _=eT t := by unfold eT;grind only)

  have oaCorr t : realAbs ((dot (Ea t) (U t)+dot (Eb t) (U t))-dot (V t) (U t))≤
      ca t*lam t*(K-dot (coordinates (X t) (α t)) (U t))+
      cb t*mu t*(K-dot (coordinates (Y t) (β t)) (U t)) := by
    have A' := (chA t).1 C cg (fun i=>Ne.symm (ac i))
    have B' := (chB t).1 C cg (fun i=>Ne.symm (bc i))
    change realAbs (dot (Ea t) (U t)-dot (P t) (U t))≤_ at A'
    change realAbs (dot (Eb t) (U t)-dot (Rb t) (U t))≤_ at B'
    unfold V
    rw [dot_add_left_real]
    have E : dot (Ea t) (U t)+dot (Eb t) (U t)-(dot (P t) (U t)+dot (Rb t) (U t))=
        (dot (Ea t) (U t)-dot (P t) (U t))+(dot (Eb t) (U t)-dot (Rb t) (U t)) := by grind only
    rw [E]
    have Ac : realAbs (dot (Ea t) (U t)-dot (P t) (U t))≤
        ((2*lam t)*(S*s t*s t*(2*(Q*PA t))*LA t*(ra:R)))*(K-dot (coordinates (X t) (α t)) (U t)) := A'
    have Bc : realAbs (dot (Eb t) (U t)-dot (Rb t) (U t))≤
        ((2*mu t)*(S*s t*s t*(2*(Q*PB t))*LB t*(rb:R)))*(K-dot (coordinates (Y t) (β t)) (U t)) := B'
    apply le_trans (dual_abs_sum_bound _ _ _ _ Ac Bc)
    have L : ca t*lam t=(2*lam t)*(S*s t*s t*(2*(Q*PA t))*LA t*(ra:R)) := by unfold ca;grind only
    have RR : cb t*mu t=(2*mu t)*(S*s t*s t*(2*(Q*PB t))*LB t*(rb:R)) := by unfold cb;grind only
    rw [L,RR]
    exact AwgnFieldToolkit.le_refl

  let kN : R := (((ra+rb)+rf:Nat):R)
  let c := (1:R)/(2*(kN+1))
  have nn : 0≤kN := nat_real_nonnegative _
  have den : 0<2*(kN+1) := by grind only
  have cp : 0<c := inverse_positive_of_positive _ den
  have cSm : c*kN≤1/2 := by
    have T := div_mul_cancel (a:=1) (show 2*(kN+1)≠0 by grind only)
    have J : 0≤c := le_of_lt cp
    change c*(2*(kN+1))=1 at T
    grind only
  let M' := M+Q*F*F
  have extra : 0≤Q*F*F := mul_nonneg (mul_nonneg Q0 nF0) nF0
  have M'0 : 0≤M' := by dsimp [M'];grind only
  have Fax t i : realAbs (dot (U t) (W t (triF i)))≤M'*s t := by
    have h := xc t C cg (triF i)
    have p := mul_le_mul_of_nonneg_left (CF t) (mul_nonneg Q0 (s0 t))
    have r := mul_le_mul_of_nonneg_right p (n0 t (o (triF i)))
    have j := mul_le_mul_of_nonneg_left (NF t i) (mul_nonneg (mul_nonneg Q0 (s0 t)) nF0)
    have l := mul_nonneg M0 (s0 t)
    dsimp [M',U]
    grind only
  have cross t i j :
      realAbs (axisDefect (W t) (triA i) (triB j))*(α t (oa i)*β t (ob j))≤G*(s t*s t)*D t := by
    have h := gs t (triA i) (triB j) (by rw [owna,ownb];exact ab _ _)
    rw [owna,ownb] at h
    have z := (capD t).2 (oa i) (ob j)
    have m := mul_le_mul_of_nonneg_right h (mul_nonneg (α0 t (oa i)) (β0 t (ob j)))
    have n := mul_le_mul_of_nonneg_left z (mul_nonneg G0 (mul_nonneg (s0 t) (s0 t)))
    dsimp [D,X,Y] at *
    grind only
  have cross' t i j :
      realAbs (axisDefect (W t) (triB j) (triA i))*(α t (oa i)*β t (ob j))≤G*(s t*s t)*D t := by
    have h := gs t (triB j) (triA i) (by rw [owna,ownb];exact Ne.symm (ab _ _))
    rw [owna,ownb,dot_comm (Z t (B (ob j)))] at h
    have z := (capD t).2 (oa i) (ob j)
    have m := mul_le_mul_of_nonneg_right h (mul_nonneg (α0 t (oa i)) (β0 t (ob j)))
    have n := mul_le_mul_of_nonneg_left z (mul_nonneg G0 (mul_nonneg (s0 t) (s0 t)))
    dsimp [D,X,Y] at *
    grind only
  have posCA t : 0≤ca t := by
    have T := mul_nonneg (mul_nonneg (mul_nonneg (s0 t) (s0 t)) (le_of_lt (lap t))) (le_of_lt (ppa t))
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by grind only) Q0) S0) (nat_real_nonnegative _)) T
  have posCB t : 0≤cb t := by
    have T := mul_nonneg (mul_nonneg (mul_nonneg (s0 t) (s0 t)) (le_of_lt (lbp t))) (le_of_lt (ppb t))
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by grind only) Q0) S0) (nat_real_nonnegative _)) T
  have P := relative_dual_three_block_raw_score_tail_finite W hW X Y U oa ob α θ β γ
    s w u lam mu D PA PB LA LB ca cb eT (fun t i=>N t (o i)) V bH bF
    K S H G F c k M' q g0 ia ib S0 Hp G0 Fp cp k0 M'0 qp gp sp wp up lp mp one
    D0 ppa ppb lap lbp αp βp αm βm θ0 γ0 sum (fun t i=>(domA t i).1) (fun t i=>(domB t i).1)
    sL wL uL UPA.2.2.2 UPB.2.2.2 al bl invA invB sw su atL btL rl dl posCA posCB eT0
    (dual_scale_const_limit _ _ al) (dual_scale_const_limit _ _ bl) eTL
    (fun t i=>n0 t _) (fun t i=>by rw [owna];exact NA t _)
    (fun t i=>by rw [ownb];exact NB t _)
    (fun t i=>by rw [owna];exact UPA.2.2.1 t _) (fun t i=>by rw [ownb];exact UPB.2.2.1 t _)
    NF cSm (dual_gram_defect_eventually_uniform W s (fun t i=>N t (o i)) H c cp (fun i=>shr _ (og i)) gc)
    gc cross cross' rhsHeavyA rhsHeavyB (fun t i=>(aV t).2.2.2.2 i |>.1) freeRhs
    (fun t=>(aV t).2.1)
    (fun t i=>cap t _ _ (ag i) cg (ac i)) (fun t i=>cap t _ _ (bg i) cg (bc i))
    (fun t i=>by rw [dot_comm];have T:=xs t (triA i) C cg (by rw [owna];exact ac _);rwa [owna] at T)
    (fun t i=>by rw [dot_comm];have T:=xs t (triB i) C cg (by rw [ownb];exact bc _);rwa [ownb] at T)
    Fax (fun t i=>le_trans (MU t i) (by dsimp [M'];grind only)) oaCorr
  have E : (fun t=>dot (orthogonalResidual (W t) (hW t) (V t)) (orthogonalResidual (W t) (hW t) (U t))) =
      (fun t=>dot (orthogonalResidual (W t) (hW t) (Zm t)) (orthogonalResidual (W t) (hW t) (U t))) := by
    funext t
    have L := (aV t).1
    change orthogonalResidual (W t) (hW t) (V t)=orthogonalResidual (W t) (hW t) (Zm t) at L
    rw [L]
  rwa [E] at P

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
