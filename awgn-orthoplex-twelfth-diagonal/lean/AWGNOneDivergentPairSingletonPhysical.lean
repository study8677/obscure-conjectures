import AWGNPhysicalPairSingletonBalanceSetup

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

theorem singleton_coordinate_weight {d : Nat} (x : Fin d→R) (μ : R) :
    coordinates (fun _ : Fin 1=>x) (fun _=>μ)=(fun j=>μ*x j) := by
  funext j
  unfold coordinates
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]

theorem singleton_weight_sum (μ : R) : finSum (fun _ : Fin 1=>μ)=μ := by
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]

set_option maxHeartbeats 6300000 in
theorem physical_one_divergent_pair_singleton_scores {m n ra rb rc k : Nat}
    (W : Nat→Fin n→Fin (n+3)→R) (W0 : Fin n→Fin (n+3)→R)
    (W0i : CoordinateIndependent W0)
    (Wo : ∀ i,dot (W0 i) (W0 i)=1) (Woo : ∀ i j,i≠j→dot (W0 i) (W0 j)=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+3)→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (s : Nat→R)
    (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t)
    (A B : Fin 2→CentroidBlock m) (T : CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i)) (tg : good T)
    (AT : ∀ i,A i≠T) (BA : ∀ i j,B i≠A j) (BT : ∀ i,B i≠T)
    (p : Fin (ra+rb)→Fin n) (pi : ∀ i j,p i=p j→i=j) (oa : Fin ra→Fin 2)
    (pa : ∀ i,o (p (Fin.castAdd rb i))=A (oa i)) (pb : ∀ j,o (p (Fin.natAdd ra j))=T)
    (hp : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (ha : ∀ t,CoordinateIndependent (fun i : Fin ra=>W t (p (Fin.castAdd rb i))))
    (hb : ∀ t,CoordinateIndependent (fun j : Fin rb=>W t (p (Fin.natAdd ra j))))
    (pB : Fin rc→Fin n) (piB : ∀ i j,pB i=pB j→i=j)
    (ob : Fin rc→Fin 2) (po : ∀ i,o (pB i)=B (ob i))
    (hc : ∀ t,CoordinateIndependent (fun j=>W t (pB j))) (h0B : CoordinateIndependent (fun j=>W0 (pB j)))
    (α δ : Nat→Fin 2→R) (αp : ∀ t i,0<α t i) (α1 : ∀ t,finSum (α t)=1)
    (δp : ∀ t i,0<δ t i) (δ1 : ∀ t,finSum (δ t)=1)
    (w LA LB : Nat→R) (wp : ∀ t,0<w t) (wL : RealConverges w 0)
    (LA0 : ∀ t,0≤LA t) (LB0 : ∀ t,0≤LB t)
    (v vb : Fin 2→Fin (n+3)→R) (y : Fin (n+3)→R)
    (cA c : R) (cAp : 0<cA) (cp : 0<c)
    (aPos : 0<dot (v 0) (v 0)) (yPos : 0<dot y y)
    (bPos : 0<dot (vb 0) (vb 0)) (bNeg : dot (vb 0) (vb 1)<0)
    (oppA : ∀ j,v 1 j= -(cA*v 0 j))
    (EA : Nat→Fin (n+3)→R) (EaL : ∀ j,RealConverges (fun t=>EA t j) (v 0 j))
    (aN : ∀ i,dot (W0 i) (v 0)=0) (yN : ∀ i,dot (W0 i) y=0) (bN : ∀ i,dot (W0 i) (vb 0)=0)
    (basis : CoordinateIndependent (Fin.cases y (Fin.cases (fun j=>v 0 j/dot (v 0) (v 0)) (fun _ : Fin 1=>vb 0))))
    (F : Fin k→CentroidBlock m) (fg : ∀ i,good (F i))
    (FA : ∀ i j,F i≠A j) (FT : ∀ i,F i≠T) (FB : ∀ i j,F i≠B j)
    (f : Fin k→Fin (n+3)→R) (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (Fmax : Fin k→R) (Fmax0 : ∀ i,0≤Fmax i)
    (live : Fin n→Prop) (isB : Fin n→Bool) (ol : Fin n→Fin 2)
    (mask : ∀ i,isB i=true→o i=B (ol i)) (coversB : ∀ i,isB i=true→∃ j,pB j=i)
    (part : ∀ i,isB i=false→live i ∨ ∃ j,p j=i)
    (liveA : ∀ i,live i→∀ j,o i≠A j) (liveT : ∀ i,live i→o i≠T) (liveB : ∀ i,live i→∀ j,o i≠B j)
    (mag : Fin n→R) (mag0 : ∀ i,live i→0≤mag i)
    (lim : Fin n→Fin (n+3)→R) (limZ : ∀ i,live i→∀ j,RealConverges (fun t=>Z t (o i) j) (lim i j)) :
    let N := fun t D=>centroidRawProfile (Z t D)
    let X := fun t i=>Z t (A i)
    let Y := fun t=>Z t T
    let BX := fun t j=>Z t (B j)
    let invA := fun t i=>compactSiteWeight (fun _ : Fin 1=>X t i) 0
    let invB := fun t i=>compactSiteWeight (fun _ : Fin 1=>BX t i) 0
    let z := fun t=>compactSiteWeight (fun _ : Fin 1=>Y t) 0
    let U := fun t=>coordinates (X t) (α t)
    let P := fun t=>orthogonalResidual (fun i : Fin ra=>W t (p (Fin.castAdd rb i))) (ha t) (U t)
    let VB := fun t=>coordinates (BX t) (δ t)
    let PB := fun t=>orthogonalResidual (fun j=>W t (pB j)) (hc t) (VB t)
    (∀ j i,RealConverges (fun t=>invA t j*X t j i) (v j i)) →
    (∀ j i,RealConverges (fun t=>invB t j*BX t j i) (vb j i)) →
    (∀ j,RealConverges (fun t=>z t*Y t j) (y j)) →
    RealConverges z 0 → (∀ j,RealConverges (fun t=>invB t j) 0) →
    (∀ j,RealConverges (fun t=>invB t j/δ t j) 0) →
    (∀ j,RealConverges (fun t=>w t*P t j) (-(c*y j))) →
    (∀ t,dot (EA t) (P t)=0) →
    (∀ j,RealConverges (fun t=>PB t j) 0) →
    (∀ t,dot (U t) (Y t)≤K) →
    (∃ err : Nat→R,(∀ t,0≤err t) ∧ RealConverges err 0 ∧
      ∀ t,realAbs (dot (U t) (Y t)-dot (P t) (Y t))≤err t*(K-dot (U t) (Y t))) →
    (∀ t i,N t (A i)≤LA t*α t i) → (∀ t i,N t (B i)≤LB t*δ t i) →
    RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*N t (A i))) 0 →
    RealConverges (fun t=>s t*s t*LB t*finSum (fun i=>δ t i*N t (B i))) 0 →
    (∀ t i,N t (F i)≤Fmax i) → (∀ t i,live i→N t (o i)≤mag i) →
    ∃ J : Nat,∃ θ β : Nat→Fin 2→R,∃ mu : Nat→R,
      (∀ t,finSum (θ t)+mu t=1 ∧ 0<mu t) ∧ (∀ t i,0<θ t i ∧ 0<β t i) ∧
      (∀ t,finSum (β t)=1) ∧
      let M := fun t j=>coordinates (X (t+J)) (θ t) j+mu t*Y (t+J) j
      let V := fun t=>coordinates (BX (t+J)) (β t)
      RealConverges (fun t=>dot (M t) (V t)) 0 ∧
      (∀ i,RealConverges (fun t=>dot (M t) (Z (t+J) (F i))) 0) ∧
      ∀ i,RealConverges (fun t=>dot (V t) (Z (t+J) (F i))) 0 := by
  intro N X Y BX invA invB z U P VB PB vl bvl yl zL bL density pl Ae pBL cap er NA NB al bl Fnorm Onorm
  have hW := frame.2.2.2.2.2.2.2.1
  have s0 := frame.2.1
  let E := fun t=>orthogonalResidual (W t) (hW t) (fun j=>invB t 0*BX t 0 j)
  obtain ⟨_,_,eN,eL⟩ := physical_normalized_centroid_reference W W0 hW W0i WL Z (B 0) (vb 0) (bvl 0) bN
  have EN t i : dot (W t i) (E t)=0 := by rw [dot_comm];exact eN _ _
  obtain ⟨J,Θ,lam,mu,amp,one,theta,dom,ray,pos,raRate,rbRate,free⟩ :=
    physical_pair_singleton_balance_setup W W0 W0i Wo Woo WL Z o good s K H Q S G frame A T ag tg
      (fun i : Fin ra=>p (Fin.castAdd rb i)) ha α αp α1 w LA wp wL v y (vb 0) cA c cAp cp aPos yPos
      oppA EA E EaL eL EN aN yN bN basis vl yl zL pl Ae cap er NA al
  let τ := fun t=>t+J
  have TS : StrictSteps τ := fun t=>by dsimp [τ];omega
  have sh (a : Nat→R) (b : R) (l : RealConverges a b) : RealConverges (fun t=>a (τ t)) b :=
    convergence_after_common_tail _ _ l J
  let W' := fun t=>W (τ t)
  let Z' := fun t=>Z (τ t)
  let s' := fun t=>s (τ t)
  let fr := physical_frame_sync_strict Z W o good s K H Q S G frame τ TS
  let T1 : Fin 1→CentroidBlock m := fun _=>T
  let oneT : Nat→Fin 1→R := fun _ _=>1
  let γT : Nat→Fin 1→R := fun t _=>mu t
  let NT := fun t=>N (τ t) T
  have sL : RealConverges s 0 := by
    have shr := frame.1 T tg
    apply nonnegative_squeeze_zero s _ shr s0
    intro t
    have H : 1≤N t T := site_profile_ge_one (fun _ : Fin 1=>Y t) 0
    have F := AwgnFieldToolkit.mul_le_mul_of_nonneg_left H (s0 t)
    grind only
  have tr : RealConverges (fun t=>s' t*s' t*NT t*NT t) 0 := by
    have L := sh _ _ (frame.1 T tg)
    have H := limit_mul _ _ _ _ L L
    have E : (fun t=>s (τ t)*N (τ t) T*(s (τ t)*N (τ t) T))=(fun t=>s' t*s' t*NT t*NT t) :=
      funext (fun t=>by dsimp [s',NT];grind only)
    rwa [E,AwgnFieldToolkit.zero_mul] at H
  have singletonProfile t : finSum (fun j=>oneT t j*N (τ t) (T1 j))=NT t := by
    change finSum (fun _ : Fin 1=>(1:R)*N (τ t) T)=_
    rw [singleton_weight_sum,Lean.Grind.Semiring.one_mul]
  have tr' : RealConverges (fun t=>s' t*s' t*NT t*finSum (fun j=>oneT t j*N (τ t) (T1 j))) 0 := by
    simpa only [singletonProfile] using tr
  have raw t : coordinates (Fin.addCases (fun i=>Z' t (A i)) (fun j=>Z' t (T1 j)))
        (Fin.addCases (Θ t) (γT t))=
      (fun j=>coordinates (X (τ t)) (Θ t) j+mu t*Y (τ t) j) := by
    have h := coordinates_of_two_row_parts (Fin.addCases (fun i=>Z' t (A i)) (fun j=>Z' t (T1 j))) (Θ t) (γT t)
    simpa only [Fin.addCases_left,Fin.addCases_right,T1,γT,singleton_coordinate_weight,X,Y,Z'] using h
  obtain ⟨J2,β,bpos,bmass,MB,MF,BF⟩ := physical_merged_groups_with_bounded_companion
    W' Z' o good s' K H Q S G fr A T1 ag (fun _=>tg) (fun i _=>AT i)
    p pi oa (fun _=>0) pa pb (fun t=>hp (τ t)) (fun t=>ha (τ t)) (fun t=>hb (τ t))
    W0 W0i (fun i j=>sh _ _ (WL i j)) (fun t=>E (τ t)) (vb 0) amp (fun t i=>eN _ i) (fun j=>sh _ _ (eL j))
    B bg BA (fun i _=>BT i) vb bPos bNeg pB piB ob po (fun t=>hc (τ t)) h0B
    (fun t=>δ (τ t)) (fun t=>invB (τ t)) (fun t=>LB (τ t)) (fun t=>δp (τ t)) (fun t=>δ1 _)
    (fun _ _=>compact_weight_positive _ _) (fun j=>sh _ _ (bL j)) (fun j=>sh _ _ (density j)) (fun _=>LB0 _)
    F fg FA (fun i _=>FT i) FB f (fun i j=>sh _ _ (fL i j)) Fmax Fmax0
    live isB ol mask coversB part liveA (fun i l _=>liveT i l) liveB mag mag0 lim (fun i l j=>sh _ _ (limZ i l j))
    (fun t=>α (τ t)) Θ oneT γT lam mu (fun t=>LA (τ t)) NT (fun _=>sp _)
    (fun t=>(one t).1) (fun t=>(one t).2.1) (fun t=>αp (τ t))
    (fun _ _=>by dsimp [oneT];grind only) (fun _=>α1 _) (fun _=>singleton_weight_sum 1)
    (fun t i=>le_of_lt (dom t i).1) (fun t _=>le_of_lt (one t).2.1)
    (fun _=>LA0 _) (fun _=>centroid_raw_profile_nonneg _) (fun t=>(one t).2.2) (sh _ _ sL)
    (fun t=>by rw [theta];unfold γT;rw [singleton_weight_sum];exact (one t).2.2)
    (fun t i=>(dom t i).2.1) (fun t _=>by have H:=(one t).2.1;dsimp [oneT,γT];grind only)
    (fun t i=>(dom t i).2.2) (fun t _=>by have H:=(one t).2.1;dsimp [oneT,γT];grind only)
    (fun _=>NA _) (fun t j=>by dsimp [T1,oneT,NT];grind only)
    (sh _ _ al) tr' (by simpa only [T1,oneT,singleton_coordinate_weight,Lean.Grind.Semiring.one_mul] using pos)
    (fun i=>by simpa only [T1,oneT,singleton_coordinate_weight,Lean.Grind.Semiring.one_mul] using raRate i)
    (fun j=>by
      have E : (1:R)*1=1 := by grind only
      simpa only [T1,oneT,singleton_coordinate_weight,Lean.Grind.Semiring.one_mul,E,
        show ∀ x:R,x/1=x by intro x;grind only] using rbRate)
    (by simpa only [T1,oneT,singleton_coordinate_weight,Lean.Grind.Semiring.one_mul] using free)
    (fun t j=>by
      change orthogonalResidual (W' t) (hW (τ t))
        (coordinates (Fin.addCases (fun i=>Z' t (A i)) (fun j=>Z' t (T1 j))) (Fin.addCases (Θ t) (γT t))) j=_
      rw [raw t]
      exact ray t j)
    (fun t=>by
      change compactSiteWeight (fun _ : Fin 1=>BX (τ t) 0) 0*siteProfile (fun _ : Fin 1=>BX (τ t) 0) 0≤1
      rw [compact_weight_profile_mass];exact AwgnFieldToolkit.le_refl)
    (fun j i=>sh _ _ (bvl j i)) (fun j=>sh _ _ (pBL j)) (fun _=>NB _) (sh _ _ bl)
    (fun _=>Fnorm _) (fun _=>Onorm _)
  refine ⟨J2+J,fun t=>Θ (t+J2),β,fun t=>mu (t+J2),fun t=>?_,fun t i=>⟨(dom _ _).1,bpos _ _⟩,bmass,?_,?_,?_⟩
  · rw [theta]
    exact ⟨(one _).2.2,(one _).2.1⟩
  · simp only [raw] at MB
    simpa only [Z',τ,Nat.add_assoc] using MB
  · simp only [raw] at MF
    simpa only [Z',τ,Nat.add_assoc] using MF
  · simpa only [raw,Z',τ,Nat.add_assoc] using BF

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
