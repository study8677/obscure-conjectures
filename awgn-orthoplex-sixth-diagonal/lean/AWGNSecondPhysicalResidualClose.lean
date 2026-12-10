import AWGNSecondEnlargedPhysicalBridge
import AWGNSecondPhysicalProjectionTail
import AWGNSecondUnrotatedCompactDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum finSum_scale CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left le_of_lt)
open AwgnBisection (StrictSteps strict_steps_mono)

theorem physical_mixed_frame_tail_reindex {m n d : Nat}
    (Z : Nat→CentroidBlock m→Fin d→R) (W : Nat→Fin n→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (τ : Nat→Nat) (ht : StrictSteps τ)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G) :
    PhysicalMixedFrameTail (fun t=>Z (τ t)) (fun t=>W (τ t)) o good (fun t=>s (τ t)) K H Q S G := by
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,wi,⟨W0,WL⟩,own0,same0,gc,xc,sm,gs,xs,cap⟩ := frame
  exact ⟨fun D Dg=>limit_along_strict_steps _ _ (shr D Dg) τ ht,
    fun t=>s0 (τ t),H0,Q0,S0,G0,og,fun t=>wi (τ t),
    ⟨W0,fun i j=>limit_along_strict_steps _ _ (WL i j) τ ht⟩,
    fun t=>own0 (τ t),fun t=>same0 (τ t),fun t=>gc (τ t),fun t=>xc (τ t),
    fun t=>sm (τ t),fun t=>gs (τ t),fun t=>xs (τ t),fun t=>cap (τ t)⟩

set_option maxHeartbeats 1700000 in
theorem physical_second_balance_resolves_opposition {m n k : Nat}
    (W : Nat→Fin n→Fin (n+3)→R) (Z : Nat→CentroidBlock m→Fin (n+3)→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (B : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : good B) (fg : ∀ i,good (F i))
    (Bd : ∀ i,B≠A i) (Fd : ∀ i j,F i≠A j) (FB : ∀ i,F i≠B)
    (s : Nat→R) (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t)
    (v : CentroidBlock m→Fin (n+3)→R) (ω : CentroidBlock m→R) (z : Fin k→Fin (n+3)→R)
    (cA : R) (cAp : 0<cA) (op : ∀ j,v (A 1) j= -(cA*v (A 0) j))
    (vp : 0<dot (v (A 0)) (v (A 0))) (qp : 0<dot (v B) (v B))
    (perp : dot (v (A 0)) (v B)=0) (ez : ∀ i,dot (v (A 0)) (z i)=0)
    (τ : Nat→Nat) (τs : StrictSteps τ)
    (res : MixedOpposingOwnerResidual W Z o A B K s (v B) z τ) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    (∀ i j,RealConverges (fun t=>Z t (F i) j) (z i j)) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ γ : Nat→Fin 3→R,
      (∀ t i,0≤γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      MixedMacroLimitEdges
        (fun t=>coordinates (fun i=>Z (τ (σ t)) (Fin.addCases (motive:=fun _=>CentroidBlock m) (m:=2) (n:=1) A (fun _=>B) i)) (γ t))
        (fun t i=>Z (τ (σ t)) (F i)) := by
  classical
  intro inv invL normL fL
  obtain ⟨r,p,po,pc,hp,α,α0,αm,LA,LA0,LAB,oldSmall,⟨N0,HB⟩,w,w0,⟨c,cp,pL,DL⟩,wL,perpz,⟨x,xprod,xneg⟩⟩ := res
  let τ0 := fun t=>τ (t+N0)
  have τ0s : StrictSteps τ0 := fun t=>by
    have X := τs (t+N0)
    unfold τ0
    have E : t+1+N0=t+N0+1 := by omega
    rwa [E]
  let W0 := fun t=>W (τ0 t)
  let Z0 := fun t=>Z (τ0 t)
  let s0 := fun t=>s (τ0 t)
  let αb := fun t=>α (t+N0)
  let wb := fun t=>w (t+N0)
  let lab := fun t=>LA (t+N0)
  let inv0 := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z0 t D) 0
  have frame0 := physical_mixed_frame_tail_reindex Z W o good s K H Q S G τ0 τ0s frame
  have αb0 t i : 0<αb t i := by
    have P := LAB (t+N0) i
    have N := site_profile_ge_one (fun _ : Fin 1=>Z0 t (A i)) 0
    change 1≤centroidRawProfile (Z0 t (A i)) at N
    have C := α0 (t+N0) i
    have LL := LA0 (t+N0)
    by_cases H : 0<αb t i
    · exact H
    · have E : α (t+N0) i=0 := by change ¬0<α (t+N0) i at H;grind only
      rw [E,AwgnFieldToolkit.mul_zero] at P
      change centroidRawProfile (Z0 t (A i))≤0 at P
      grind only
  have inv0L D Dg : RealConverges (fun t=>inv0 t D) (ω D) := limit_along_strict_steps _ _ (invL D Dg) τ0 τ0s
  have norm0L D Dg j : RealConverges (fun t=>inv0 t D*Z0 t D j) (v D j) :=
    limit_along_strict_steps _ _ (normL D Dg j) τ0 τ0s
  obtain ⟨uA,uB,uF,idx,ρ,idxI,oa,ob,ca,cb,fa,fb,hUnion⟩ :=
    second_union_owner_frame W0 frame0.2.2.2.2.2.2.2.1 o A B Bd
  let pu := fun i : Fin (uA+uB)=>idx (Fin.castAdd uF i)
  have pui i j (Eq : pu i=pu j) : i=j :=
    Fin.ext (congrArg (fun k : Fin ((uA+uB)+uF)=>k.val) (idxI _ _ Eq))
  have cover i : ∃ j,p i=pu j := by
    obtain ⟨j,E⟩ := ca (p i) (po i)
    exact ⟨Fin.castAdd uB j,E.symm⟩
  let old := fun t i=>orthogonalResidual (fun j=>W0 t (p j)) (hp (t+N0)) (Z0 t (A i))
  let Uold := fun t=>coordinates (fun i=>Z0 t (A i)) (αb t)
  let Pold := fun t=>orthogonalResidual (fun j=>W0 t (p j)) (hp (t+N0)) (Uold t)
  let new := fun t D=>orthogonalResidual (fun i=>W0 t (pu i)) (hUnion t) (Z0 t D)
  let E := fun t j=>inv0 t (A 0)*old t 0 j
  let Gv := fun t j=>inv0 t B*new t B j
  obtain ⟨EL,GL,J,γ,θ,rW,γ0,γ1,θB,rP,γA,γB,ex,ey,rL,aRate⟩ :=
    prepare_second_weights_in_physical_union W0 Z0 o good A B ag bg s0 K H Q S G frame0
      p pu (fun t=>hp (t+N0)) hUnion pui cover αb αb0 (fun t=>αm (t+N0)) wb (fun t=>w0 (t+N0))
      (fun i=>v (A i)) (v B) c cA cp cAp op vp qp perp
      (fun i=>norm0L _ (ag i)) (norm0L _ bg)
      (fun j=>convergence_after_common_tail _ _ (pL j) N0)
      (fun t=>HB (t+N0) (by omega))
  let sh := fun t=>t+J
  have shs : StrictSteps sh := by intro t; unfold sh;omega
  let shL (X : Nat→R) (a : R) (h : RealConverges X a) := convergence_after_common_tail X a h J
  have oldBudget : RealConverges (fun t=>s0 (sh t)*s0 (sh t)*lab (sh t)*
      finSum (fun i=>αb (sh t) i*centroidRawProfile (Z0 (sh t) (A i)))) 0 :=
    shL _ _ (convergence_after_common_tail _ _ oldSmall N0)
  let Z1 := fun t=>Z0 (sh t)
  let W1 := fun t=>W0 (sh t)
  let s1 := fun t=>s0 (sh t)
  have frame1 := physical_mixed_frame_tail_reindex Z0 W0 o good s0 K H Q S G sh shs frame0
  let EL1 := fun t=>E (sh t)
  let GL1 := fun t=>Gv (sh t)
  let E1 := fun t (i : Fin (uA+uB))=>W1 t (pu i)
  let src : Fin 3→CentroidBlock m := Fin.addCases (motive:=fun _=>CentroidBlock m) (m:=2) (n:=1) A (fun _=>B)
  have shN i : RealConverges (fun t=>s1 t*centroidRawProfile (Z1 t (o i))) 0 :=
    frame1.1 _ (frame1.2.2.2.2.2.2.1 i)
  let U := fun t=>coordinates (fun i=>Z1 t (src i)) (γ t)
  let P := fun t=>orthogonalResidual (E1 t) (hUnion (sh t)) (U t)
  have pEq t : P t=coordinates (secondTripleVector (fun i=>new (sh t) (A i)) (new (sh t) B)) (γ t) := by
    unfold P U
    rw [weighted_projection_residual_commute]
    congr
    funext i
    refine Fin.addCases (m:=2) (n:=1) (fun i=>?_) (fun i=>?_) i
    · simp only [src,secondTripleVector,Fin.addCases_left]
      rfl
    · simp only [src,secondTripleVector,Fin.addCases_right]
      rfl
  have normD t :
      finSum (fun i=>αb t i*(K-dot (Z0 t (A i)) (Z0 t B)))=K-dot (Uold t) (Z0 t B) := by
    have eq : (fun i=>αb t i*(K-dot (Z0 t (A i)) (Z0 t B))) =
        (fun i=>K*αb t i-αb t i*dot (Z0 t B) (Z0 t (A i))) := by
      funext i;rw [dot_comm (Z0 t B)];grind only
    rw [eq,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_scale,αm,
      ←dot_coordinates,dot_comm (Z0 t B)]
    grind only
  have DL0 : RealConverges (fun t=>wb t*inv0 t B*finSum (fun i=>αb t i*(K-dot (Z0 t (A i)) (Z0 t B))))
      (c*dot (v B) (v B)) := by
    have T := convergence_after_common_tail _ _ DL N0
    have E : (fun t=>wb t*inv0 t B*finSum (fun i=>αb t i*(K-dot (Z0 t (A i)) (Z0 t B))))=
        (fun t=>wb t*inv0 t B*(K-dot (Uold t) (Z0 t B))) := by funext t;rw [normD]
    rw [E]
    exact T
  have uRate0 (D : CentroidBlock m) (Dg : good D) : RealConverges (fun t=>s0 t/inv0 t D) 0 := by
    have H := frame0.1 D Dg
    have E : (fun t=>s0 t/inv0 t D)=(fun t=>s0 t*centroidRawProfile (Z0 t D)) := by
      funext t
      have I := compact_weight_profile_mass (fun _ : Fin 1=>Z0 t D) 0
      have op := compact_weight_positive (fun _ : Fin 1=>Z0 t D) 0
      change inv0 t D*centroidRawProfile (Z0 t D)=1 at I
      have J : (s0 t/inv0 t D)*inv0 t D=s0 t := AwgnFieldToolkit.div_mul_cancel (by change inv0 t D≠0;exact fun hz=>by rw [hz,AwgnFieldToolkit.zero_mul] at I;grind only)
      have K := congrArg (fun x:R=>x*centroidRawProfile (Z0 t D)) J
      grind only
    rwa [←E] at H
  obtain ⟨a,b,a0,b0,aL,bL,Jb,budget⟩ := second_physical_projection_budget_tail W1 Z1 o A B good ag bg Bd
    s1 K H Q S G (fun t=>sp (τ0 (sh t))) frame1 idx ρ idxI oa ob (fun t=>hUnion (sh t))
    (fun t=>αb (sh t)) θ γ rW (fun t=>lab (sh t)) (fun t=>wb (sh t)) (fun t=>inv0 (sh t) B)
    (c*dot (v B) (v B)) c (fun t=>w0 (sh t+N0)) (fun t=>compact_weight_positive _ _) rP cp
    (fun t=>αb0 (sh t)) γ0 γ1 θB γA γB (fun t=>LA0 (sh t+N0)) (fun t=>LAB (sh t+N0))
    oldBudget (shL _ _ DL0) rL aRate (shL _ _ (uRate0 B bg))
  let cut := fun t=> t+Jb
  let tc := fun t=>sh (cut t)
  let CL (X : Nat→R) (a : R) (p : RealConverges X a) := convergence_after_common_tail X a p Jb
  let tcL (X : Nat→R) (a : R) (p : RealConverges X a) := CL _ _ (shL _ _ p)
  obtain ⟨shr,sn,Hn,Qn,Sn,Gn,og,wi,⟨Wlim,WL⟩,own,same,gc,xc,sm,gs,xs,cap⟩ := frame1
  have doN i : RealConverges (fun t=>s1 t*centroidRawProfile (Z1 t (o i))) 0 := shr _ (og i)
  have gc' t i j : realAbs (axisDefect (W1 t) i j)≤
      H*(s1 t*centroidRawProfile (Z1 t (o i)))*(s1 t*centroidRawProfile (Z1 t (o j))) := by
    have T:=gc t i j
    grind only
  have xc' t D (Dg : good D) j : realAbs (dot (Z1 t D) (W1 t j))≤
      Q*(s1 t*centroidRawProfile (Z1 t (o j)))*centroidRawProfile (Z1 t D) := by
    have T:=xc t D Dg j
    grind only
  have OR := physical_owner_orthonormal_limit W1 Wlim WL (fun t i=>centroidRawProfile (Z1 t (o i))) s1 H doN gc'
  have norm D (Dg : good D) : ∀ i,dot (Wlim i) (v D)=0 := by
    have G : RealConverges (fun t=>inv0 (sh t) D*centroidRawProfile (Z1 t D)) 1 := by
      have eq : (fun t=>inv0 (sh t) D*centroidRawProfile (Z1 t D))=fun _=>1 :=
        funext (fun t=>compact_weight_profile_mass (fun _ : Fin 1=>Z1 t D) 0)
      rw [eq];exact limit_const 1
    exact normalized_physical_owner_orthogonality W1 Wlim WL (fun t i=>centroidRawProfile (Z1 t (o i))) s1 Q doN
      (fun t=>Z1 t D) (fun t=>inv0 (sh t) D) (fun t=>centroidRawProfile (Z1 t D)) (v D) 1
      (fun t=>le_of_lt (compact_weight_positive _ _)) G (fun j=>shL _ _ (norm0L _ Dg j)) (fun t=>xc' t D Dg)
  have fL1 i j : RealConverges (fun t=>Z1 t (F i) j) (z i j) :=
    shL _ _ (limit_along_strict_steps _ _ (fL i j) τ0 τ0s)
  have normF i : ∀ j,dot (Wlim j) (z i)=0 := by
    have M : RealConverges (fun t=>centroidRawProfile (Z1 t (F i))) (1+coordSize (z i)) :=
      limit_add _ _ _ _ (limit_const 1) (coord_size_general_limit _ _ (fL1 i))
    exact normalized_physical_owner_orthogonality W1 Wlim WL (fun t i=>centroidRawProfile (Z1 t (o i))) s1 Q doN
      (fun t=>Z1 t (F i)) (fun _=>1) (fun t=>centroidRawProfile (Z1 t (F i))) (z i) _
      (fun _=>by grind) (by simpa only [Lean.Grind.Semiring.one_mul] using M)
      (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using fL1 i j) (fun t=>xc' t _ (fg i))
  have goodSrc (i : Fin 3) : good (src i) := by
    refine Fin.addCases (m:=2) (n:=1) (fun i=>?_) (fun i=>?_) i
    · simpa only [src,Fin.addCases_left] using ag i
    · simpa only [src,Fin.addCases_right] using bg
  have Ucap t D (Dg : good D) (da : ∀ j,D≠A j) (db : D≠B) : dot (U t) (Z1 t D)≤K := by
    rw [dot_comm]
    unfold U
    rw [dot_coordinates]
    have X := AwgnFieldProjection.finSum_le (fun i=>γ t i*dot (Z1 t D) (Z1 t (src i)))
      (fun i=>K*γ t i) (fun i=>by
        rw [dot_comm]
        have ne : src i≠D := by
          refine Fin.addCases (m:=2) (n:=1) (fun i=>?_) (fun i=>?_) i
          · simpa only [src,Fin.addCases_left] using Ne.symm (da i)
          · simpa only [src,Fin.addCases_right] using Ne.symm db
        have H := mul_le_mul_of_nonneg_left (cap t _ _ (goodSrc i) Dg ne) (le_of_lt (γ0 t i))
        grind only)
    rw [finSum_scale,γ1] at X
    grind only
  have Lprod t : P t=coordinates (secondTripleVector (fun i=>new (sh t) (A i)) (new (sh t) B)) (γ t) := pEq t
  have owned t i (hi : (∃ j,o i=A j) ∨ o i=B) : dot (W1 t i) (P t)=0 := by
    rcases hi with h|h
    · obtain ⟨j,rfl⟩ := ca i h
      exact orthogonal_residual_spec (E1 t) (hUnion (sh t)) (U t) (Fin.castAdd uB j)
    · obtain ⟨j,rfl⟩ := cb i h
      exact orthogonal_residual_spec (E1 t) (hUnion (sh t)) (U t) (Fin.natAdd uA j)
  have extNe i (ni : ¬((∃ j,o i=A j) ∨ o i=B)) : (∀ j,o i≠A j) ∧ o i≠B :=
    ⟨fun j h=>ni (Or.inl ⟨j,h⟩),fun h=>ni (Or.inr h)⟩
  have bx (D : CentroidBlock m) (Dg : good D) : RealConverges (fun t=>b t/inv0 (sh t) D) 0 := by
    have H := bL D Dg
    have J : (fun t=>b t/inv0 (sh t) D)=(fun t=>b t*centroidRawProfile (Z1 t D)) := by
      funext t
      have X := compact_weight_profile_mass (fun _ : Fin 1=>Z1 t D) 0
      change inv0 (sh t) D*centroidRawProfile (Z1 t D)=1 at X
      have Y : (b t/inv0 (sh t) D)*inv0 (sh t) D=b t :=
        AwgnFieldToolkit.div_mul_cancel (b:=inv0 (sh t) D) (by
          intro hn; rw [hn,AwgnFieldToolkit.zero_mul] at X;grind only)
      have J := congrArg (fun x:R=>x*centroidRawProfile (Z1 t D)) Y
      grind only
    rwa [←J] at H
  obtain ⟨σ,σs,edges⟩ := second_line_dispatch_in_unrotated_frame
    (fun t=>U (cut t)) (fun t=>P (cut t)) (fun t=>EL1 (cut t)) (fun t=>GL1 (cut t))
    (fun t i=>Z1 (cut t) (F i)) (fun t=>W1 (cut t)) (fun t i=>Z1 (cut t) (o i))
    (fun t=>b (cut t)) (fun t=>a (cut t)) (fun t i=>inv0 (tc t) (o i)) K
    (v (A 0)) (v B) z (fun i=>v (o i)) (fun i=>ω (o i))
    (fun i=>(∃ j,o i=A j) ∨ o i=B)
    (CL _ _ aL) (fun t=>b0 (cut t)) (fun t=>a0 (cut t)) Wlim (fun i j=>CL _ _ (WL i j)) OR.1 OR.2
    (fun t i h=>owned (cut t) i h) (fun t i _=>compact_weight_positive (fun _ : Fin 1=>Z1 (cut t) (o i)) 0)
    (fun i _=>tcL _ _ (inv0L _ (og i))) (fun i _=>CL _ _ (bx _ (og i)))
    (fun i _ j=>tcL _ _ (norm0L _ (og i) j))
    (fun t i h=>Ucap (cut t) (o i) (og i) (extNe i h).1 (extNe i h).2)
    (fun t i h=>(budget (cut t) (by dsimp [cut];omega)).1 _ (og i) (extNe i h).1 (extNe i h).2)
    (fun t i h=>(budget (cut t) (by dsimp [cut];omega)).2 _ (extNe i h).1 (extNe i h).2)
    (fun j=>tcL _ _ (EL j))
    (fun t=>by rw [Lprod];exact ex _)
    (fun j=>tcL _ _ (GL j))
    (fun t=>by rw [Lprod];exact ey _)
    (fun i j=>CL _ _ (fL1 i j)) (norm _ (ag 0)) vp (norm _ bg) qp perp normF ez perpz
    (fun t i=>Ucap (cut t) (F i) (fg i) (Fd i) (FB i))
    (fun t i=>(budget (cut t) (by dsimp [cut];omega)).1 _ (fg i) (Fd i) (FB i))
  let τ' := fun t=>tc (σ t)+N0
  have τs' : StrictSteps τ' := by
    intro t
    have H:=σs t
    dsimp [τ',tc,sh,cut]
    omega
  exact ⟨τ',τs',fun t=>γ (cut (σ t)),fun t i=>le_of_lt (γ0 _ _),fun t=>γ1 _,edges⟩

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
