import AWGNSecondPhysicalResidualClose
import AWGNSecondExteriorPolarLine

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum finSum_scale CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 1700000 in
/-- Prepare the second balance on the pair and its opposing exterior
ray, without assuming any condition on the fourth heavy ray. -/
theorem physical_second_boundary_prepare {m n r : Nat}
    (W : Nat→Fin n→Fin (n+3)→R) (Z : Nat→CentroidBlock m→Fin (n+3)→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 2→CentroidBlock m) (B : CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : good B)
    (Bd : ∀ i,B≠A i)
    (s : Nat→R) (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t)
    (v : CentroidBlock m→Fin (n+3)→R) (ω : CentroidBlock m→R)
    (cA : R) (cAp : 0<cA) (op : ∀ j,v (A 1) j= -(cA*v (A 0) j))
    (vp : 0<dot (v (A 0)) (v (A 0))) (qp : 0<dot (v B) (v B))
    (perp : dot (v (A 0)) (v B)=0)
    (τ : Nat→Nat) (τs : StrictSteps τ)
    (p : Fin r→Fin n) (po : ∀ i,∃ j,o (p i)=A j)
    (hp : ∀ t,CoordinateIndependent (fun i=>W (τ t) (p i)))
    (α : Nat→Fin 2→R) (LA w : Nat→R)
    (α0 : ∀ t i,0≤α t i) (αm : ∀ t,finSum (α t)=1)
    (LA0 : ∀ t,0≤LA t)
    (LAB : ∀ t i,centroidRawProfile (Z (τ t) (A i))≤LA t*α t i)
    (oldSmall : RealConverges (fun t=>s (τ t)*s (τ t)*LA t*
      finSum (fun i=>α t i*centroidRawProfile (Z (τ t) (A i)))) 0)
    (w0 : ∀ t,0<w t) (c : R) (cp : 0<c) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    let Uold := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
    let Pold := fun t=>orthogonalResidual (fun i=>W (τ t) (p i)) (hp t) (Uold t)
    (∀ t,dot (orthogonalResidual (fun i=>W (τ t) (p i)) (hp t) (Z (τ t) (A 0))) (Pold t)=0) →
    (∀ j,RealConverges (fun t=>w t*Pold t j) (-(c*v B j))) →
    RealConverges (fun t=>w t*inv (τ t) B*(K-dot (Uold t) (Z (τ t) B))) (c*dot (v B) (v B)) →
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ cut : Nat→Nat,StrictSteps cut ∧ ∃ l : Nat,∃ pu : Fin l→Fin n,
      (∀ i,(∃ j,o (pu i)=A j) ∨ o (pu i)=B) ∧
      (∀ i,((∃ j,o i=A j) ∨ o i=B)→∃ j,pu j=i) ∧
      (∀ i j,pu i=pu j→i=j) ∧
      ∃ h : ∀ t,CoordinateIndependent (fun i=>W (τ (cut t)) (pu i)),
      ∃ γ : Nat→Fin 3→R,∃ θ : Nat→Fin 2→R,∃ rW a b : Nat→R,
        (∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
        (∀ t i,α (cut t) i/2≤θ t i ∧ θ t i≤2*α (cut t) i) ∧
        (∀ t,0<rW t) ∧ (∀ t i,γ t (Fin.castAdd 1 i)*(1+rW t)=θ t i) ∧ (∀ t,γ t 2*(1+rW t)=rW t) ∧
        RealConverges (fun t=>w (cut t)*rW t/inv (τ (cut t)) B) c ∧
        (∀ i,RealConverges (fun t=>s (τ (cut t))/(w (cut t)*α (cut t) i)) 0) ∧
        (∀ t,0≤a t) ∧ (∀ t,0≤b t) ∧ RealConverges a 0 ∧
        (∀ D,good D→RealConverges (fun t=>b t/inv (τ (cut t)) D) 0) ∧
        ∃ Re Rq : Nat→Fin (n+3)→R,
          (∀ j,RealConverges (fun t=>Re t j) (v (A 0) j)) ∧
          (∀ j,RealConverges (fun t=>Rq t j) (v B j)) ∧
          let src : Fin 3→CentroidBlock m := Fin.addCases (m:=2) (n:=1) A (fun _=>B)
          let U := fun t=>coordinates (fun i=>Z (τ (cut t)) (src i)) (γ t)
          let P := fun t=>orthogonalResidual (fun i=>W (τ (cut t)) (pu i)) (h t) (U t)
          (∀ t,dot (Re t) (P t)=0) ∧ (∀ t,dot (Rq t) (P t)=0) ∧
          (∀ t D,good D→(∀ i,D≠A i)→D≠B→dot (U t) (Z (τ (cut t)) D)≤K ∧
            realAbs (dot (U t) (Z (τ (cut t)) D)-dot (P t) (Z (τ (cut t)) D))≤a t*(K-dot (U t) (Z (τ (cut t)) D))) ∧
          (∀ t i,(∀ j,o i≠A j)→o i≠B→realAbs (dot (W (τ (cut t)) i) (P t))≤b t*(K-dot (U t) (Z (τ (cut t)) (o i)))) := by
  classical
  intro inv Uold₀ Pold₀ HB pL DL invL normL
  let N0 := 0
  have HBN t (_ : N0≤t) := HB t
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
      (fun t=>HBN (t+N0) (by omega))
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
  let μ := fun t=>tc t+N0
  have hμ : StrictSteps μ := by
    intro t
    dsimp [μ,tc,sh,cut]
    omega
  have ownMap (i : Fin (uA+uB)) : (∃ j,o (pu i)=A j) ∨ o (pu i)=B := by
    refine Fin.addCases (m:=uA) (n:=uB) (fun i=>?_) (fun i=>?_) i
    · exact Or.inl ⟨ρ i,oa i⟩
    · exact Or.inr (ob i)
  have ownSur i (H : (∃ j,o i=A j) ∨ o i=B) : ∃ j,pu j=i := by
    rcases H with H|H
    · obtain ⟨j,E⟩ := ca i H
      exact ⟨Fin.castAdd uB j,E⟩
    · obtain ⟨j,E⟩ := cb i H
      exact ⟨Fin.natAdd uA j,E⟩
  refine ⟨μ,hμ,uA+uB,pu,ownMap,ownSur,pui,fun t=>hUnion (tc t),fun t=>γ (cut t),
    fun t=>θ (cut t),fun t=>rW (cut t),fun t=>a (cut t),fun t=>b (cut t),
    fun t=>γ0 _,fun t=>γ1 _,fun t=>θB (cut t),fun t=>rP _,fun t=>γA _,fun t=>γB _,
    CL _ _ rL,fun i=>CL _ _ (aRate i),fun t=>a0 _,fun t=>b0 _,CL _ _ aL,
    fun D dg=>CL _ _ (bx D dg),fun t=>EL1 (cut t),fun t=>GL1 (cut t),
    fun j=>tcL _ _ (EL j),fun j=>tcL _ _ (GL j),?_,?_,?_,?_⟩
  · intro t
    change dot (EL1 (cut t)) (P (cut t))=0
    rw [Lprod]
    exact ex _
  · intro t
    change dot (GL1 (cut t)) (P (cut t))=0
    rw [Lprod]
    exact ey _
  · intro t D dg ad bd
    have nd : Jb≤cut t := by unfold cut;omega
    exact ⟨Ucap (cut t) D dg ad bd,(budget (cut t) nd).1 D dg ad bd⟩
  · intro t i ad bd
    have nd : Jb≤cut t := by unfold cut;omega
    exact (budget (cut t) nd).2 i ad bd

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
