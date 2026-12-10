import AWGNSecondBoundaryFrameDispatch
import AWGNSecondMacroReadyForThird
import AWGNFourInteriorUnionFrame

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 3200000 in
theorem physical_second_boundary_linked_subsequence {m n r k : Nat}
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
    (w0 : ∀ t,0<w t) (c : R) (cp : 0<c)  
    (Wlim : Fin n→Fin (n+3)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (Wlim i j))
    (D : CentroidBlock m) (F : Fin k→CentroidBlock m) (z : Fin k→Fin (n+3)→R)
    (dg : good D) (fg : ∀ i,good (F i))
    (da : ∀ j,D≠A j) (db : D≠B) (fa : ∀ i j,F i≠A j) (fb : ∀ i,F i≠B)
    (Rot : FixedOrthogonalMap (n+3)) (rot : ∀ i,Rot.run (Wlim i)=basisVec (Fin.castAdd 3 i))
    (eh : ∀ i : Fin n,Rot.run (v (A 0)) (Fin.castAdd 3 i)=0)
    (qh : InCommonNormalPlane (Rot.run (v (A 0))) (Rot.run (v B)))
    (xh : InCommonNormalPlane (Rot.run (v (A 0))) (Rot.run (v D)))
    (dx : 0<dot (v D) (v D)) (qx : dot (v B) (v D)=0)
    (zh : ∀ i,InCommonNormalPlane (Rot.run (v (A 0))) (Rot.run (z i)))
    (zq : ∀ i,dot (v B) (z i)=0) (zx : ∀ i,dot (v D) (z i)≤0)
    (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (z i j))
    (d0 : ω D=0)
    (og : ∀ i,good (o i)) (AD : ∀ i j,A i=A j→i=j)
    (αp : ∀ t i,0<α t i) (wL : RealConverges w 0) (K0 : 0≤K)
    (aFirst : Nat→R) (aFirst0 : ∀ t,0≤aFirst t) (aFirstL : RealConverges aFirst 0)
    (Bnorm : ∀ i,dot (Wlim i) (v B)=0) (B0 : ω B=0) : 
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    let Uold := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
    let Pold := fun t=>orthogonalResidual (fun i=>W (τ t) (p i)) (hp t) (Uold t)
    (∀ t,dot (orthogonalResidual (fun i=>W (τ t) (p i)) (hp t) (Z (τ t) (A 0))) (Pold t)=0) →
    (∀ j,RealConverges (fun t=>w t*Pold t j) (-(c*v B j))) →
    (∀ t,dot (Uold t) (Z (τ t) B)≤K) →
    (∀ t,realAbs (dot (Uold t) (Z (τ t) B)-dot (Pold t) (Z (τ t) B))≤aFirst t*(K-dot (Uold t) (Z (τ t) B))) →
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ μ σ : Nat→Nat, StrictSteps μ ∧ StrictSteps σ ∧
      ∃ l : Nat,∃ p2 : Fin l→Fin n,(∀ i,(∃ j,o (p2 i)=A j) ∨ o (p2 i)=B) ∧
      (∀ i,((∃ j,o i=A j) ∨ o i=B)→∃ j,p2 j=i) ∧
      (∀ i j,p2 i=p2 j→i=j) ∧
      ∃ h2 : ∀ t,CoordinateIndependent (fun i=>W (τ (μ t)) (p2 i)),
      ∃ γ : Nat→Fin 3→R,∃ θ : Nat→Fin 2→R,∃ rW a : Nat→R,
      (∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      (∀ t i,α (μ t) i/2≤θ t i ∧ θ t i≤2*α (μ t) i) ∧
      (∀ t,0<rW t) ∧ (∀ t i,γ t (Fin.castAdd 1 i)*(1+rW t)=θ t i) ∧ (∀ t,γ t 2*(1+rW t)=rW t) ∧
      RealConverges (fun t=>w (μ t)*rW t/inv (τ (μ t)) B) c ∧
      (∀ i,RealConverges (fun t=>s (τ (μ t))/(w (μ t)*α (μ t) i)) 0) ∧
      (∀ t,0≤a t) ∧ RealConverges a 0 ∧
      ∃ Re Rq : Nat→Fin (n+3)→R,
      (∀ j,RealConverges (fun t=>Re t j) (v (A 0) j)) ∧
      (∀ j,RealConverges (fun t=>Rq t j) (v B j)) ∧
      let src : Fin 3→CentroidBlock m := Fin.addCases (m:=2) (n:=1) A (fun _=>B)
      let U := fun t=>coordinates (fun i=>Z (τ (μ t)) (src i)) (γ t)
      let P := fun t=>orthogonalResidual (fun i=>W (τ (μ t)) (p2 i)) (h2 t) (U t)
      (∀ t,dot (Re t) (P t)=0) ∧ (∀ t,dot (Rq t) (P t)=0) ∧
      (∀ j,RealConverges (fun t=>w (μ t)*(1+rW t)*P t j) 0) ∧
      (∀ i j,RealConverges (fun t=>s (τ (μ t))*s (τ (μ t))*
        zeroSelfDeficit (fun i=>Z (τ (μ t)) (src i)) K i j*γ t j/γ t i) 0) ∧
      (∀ t,dot (U t) (Z (τ (μ t)) D)≤K) ∧
      (∀ t,realAbs (dot (U t) (Z (τ (μ t)) D)-dot (P t) (Z (τ (μ t)) D))≤a t*(K-dot (U t) (Z (τ (μ t)) D))) ∧
      ((∃ C : Fin (k+1)→Fin (k+1)→R,(∀ i j,0≤C i j) ∧
        (∀ i j,i≠j→RealConverges (fun t=>dot (Fin.cases (U (σ t)) (fun i=>Z (τ (μ (σ t))) (F i)) i)
          (Fin.cases (U (σ t)) (fun i=>Z (τ (μ (σ t))) (F i)) j)) (C i j))) ∨
       ∃ c2:R,0<c2 ∧ let w2 := fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0
         RealConverges w2 0 ∧ (∀ j,RealConverges (fun t=>w2 t*P (σ t) j) (-(c2*v D j))) ∧
         ∀ i,z i=(fun _=>0)) := by
  intro inv Uold Pold exactOld oldL capFirst errFirst invL normL
  have up t D : 0<inv t D := compact_weight_positive _ _
  have before := fun (X : Nat→R) (x : R) (h : RealConverges X x)=>limit_along_strict_steps X x h τ τs
  have binv := invL B bg
  rw [B0] at binv
  have deficit := opposing_macro_deficit_product_limit Uold Pold (fun t=>Z (τ t) B)
    w (fun t=>inv (τ t) B) aFirst K c (v B) wL (before _ _ binv)
    (fun t=>AwgnFieldToolkit.le_of_lt (w0 t)) (fun t=>AwgnFieldToolkit.le_of_lt (up _ _))
    aFirstL aFirst0 oldL (fun j=>before _ _ (normL B bg j)) capFirst errFirst
  obtain ⟨μ,mus,l,p2,pOwn,pCover,pi,h2,γ,θ,rW,a,b,γ0,γ1,θB,r0,γA,γB,rL,sL,a0,b0,aL,bL,
    e,q,eL,qL,e0,q0,errors,axes⟩ := physical_second_boundary_prepare W Z o good A B ag bg Bd s K H Q S G
    frame sp v ω cA cAp op vp qp perp τ τs p po hp α LA w α0 αm LA0 LAB oldSmall w0 c cp
    exactOld oldL deficit invL normL
  let f := fun t=>τ (μ t)
  have st : StrictSteps f := fun t=>by
    have H : μ t+1≤μ (t+1) := mus t
    have J := AwgnBisection.strict_steps_mono τ τs (μ t+1) (μ (t+1)) H
    exact Nat.lt_of_lt_of_le (τs (μ t)) J
  have FL (X : Nat→R) (x : R) (h : RealConverges X x) :=
    limit_along_strict_steps X x h f st
  obtain ⟨σ,ss,rule⟩ := physical_second_boundary_frame_dispatch (fun t=>W (f t)) Wlim
    (fun i j=>FL _ _ (WL i j)) (fun t=>Z (f t)) o good A B D F dg fg da db fa fb og p2 pCover h2
    γ a b K a0 b0 aL ω v z Rot rot eh vp qh qp xh dx qx zh zq zx e q eL qL
    (fun i j=>FL _ _ (fL i j)) (fun D dg=>FL _ _ (invL D dg))
    (fun D dg j=>FL _ _ (normL D dg j)) bL d0 e0 q0 errors axes
  have ML (X : Nat→R) (x : R) (h : RealConverges X x) :=
    limit_along_strict_steps X x h μ mus
  have frameF := physical_mixed_frame_tail_reindex Z W o good s K H Q S G f st frame
  let U2 := fun t=>coordinates (fun i=>Z (f t) (A i)) (α (μ t))
  let A' := fun t i=>orthogonalResidual (fun j=>W (f t) (p2 j)) (h2 t) (Z (f t) (A i))
  let B' := fun t=>orthogonalResidual (fun j=>W (f t) (p2 j)) (h2 t) (Z (f t) B)
  have unionCovered i : ∃ j,p i=p2 j := by
    obtain ⟨j,E⟩ := pCover (p i) (Or.inl (po i))
    exact ⟨j,E.symm⟩
  obtain ⟨firstL,projL⟩ := physical_union_normalized_limits (fun t=>W (f t)) Wlim
    (fun i j=>FL _ _ (WL i j)) (fun t=>Z (f t)) o good (fun t=>s (f t)) K H Q S G frameF
    p p2 pi unionCovered (fun t=>hp (μ t)) h2 U2 (fun t=>w (μ t)) (fun j=> -(c*v B j))
    (fun i=>by
      rw [show (fun j=> -(c*v B j))=(fun j=>(-c)*v B j) by funext j;grind only,
        dot_scale_right_real,Bnorm,AwgnFieldToolkit.mul_zero])
    (fun j=>ML _ _ (oldL j))
  have F1 j : RealConverges (fun t=>w (μ t)*(α (μ t) 0*A' t 0 j+α (μ t) 1*A' t 1 j)) (-(c*v B j)) := by
    have E t : orthogonalResidual (fun j=>W (f t) (p2 j)) (h2 t) (U2 t) =
        (fun j=>α (μ t) 0*A' t 0 j+α (μ t) 1*A' t 1 j) := by
      unfold U2
      rw [weighted_projection_residual_commute]
      funext j
      change α (μ t) 0*A' t 0 j+(α (μ t) 1*A' t 1 j+0)=_
      grind only
    simpa only [E] using firstL j
  let src := pairExteriorSources A (fun _ : Fin 1=>B)
  have srcG (i : Fin 3) : good (src i) := Fin.addCases (m:=2) (n:=1)
    (fun i=>by simpa only [src,pairExteriorSources_left] using ag i)
    (fun i=>by simpa only [src,pairExteriorSources_right] using bg) i
  have si (i j : Fin 3) : src i=src j→i=j := by
    refine Fin.addCases (m:=2) (n:=1) (fun i=>?_) (fun i=>?_) i
    · refine Fin.addCases (m:=2) (n:=1) (fun j=>?_) (fun j=>?_) j
      · simp only [src,pairExteriorSources_left]
        intro E
        rw [AD i j E]
      · simp only [src,pairExteriorSources_left,pairExteriorSources_right]
        intro E
        exact False.elim (Bd i E.symm)
    · refine Fin.addCases (m:=2) (n:=1) (fun j=>?_) (fun j=>?_) j
      · simp only [src,pairExteriorSources_left,pairExteriorSources_right]
        intro E
        exact False.elim (Bd j E)
      · intro _
        rw [Subsingleton.elim i j]
  have mapEq {d : Nat} (T : CentroidBlock m→Fin d→R) :
      pairExteriorSources (fun i=>T (A i)) (fun _ : Fin 1=>T B)=(fun i=>T (src i)) := by
    funext i
    refine Fin.addCases (m:=2) (n:=1) (fun i=>?_) (fun i=>?_) i
    · simp only [src,pairExteriorSources_left]
    · simp only [src,pairExteriorSources_right]
  have cap3 t i j (ne : i≠j) : dot (pairExteriorSources (fun i=>Z (f t) (A i)) (fun _ : Fin 1=>Z (f t) B) i)
      (pairExteriorSources (fun i=>Z (f t) (A i)) (fun _ : Fin 1=>Z (f t) B) j)≤K := by
    rw [mapEq]
    exact frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (srcG i) (srcG j) (fun E=>ne (si i j E))
  have sB : RealConverges (fun t=>s (f t)/inv (f t) B) 0 := by
    have E : (fun t=>s (f t)/inv (f t) B)=(fun t=>s (f t)*centroidRawProfile (Z (f t) B)) := by
      funext t
      have H : inv (f t) B*centroidRawProfile (Z (f t) B)=1 := compact_weight_profile_mass _ _
      have T := AwgnFieldToolkit.div_mul_cancel (a := s (f t)) (show inv (f t) B≠0 from by have HH:=up (f t) B;grind only)
      grind only
    rw [E]
    exact frameF.1 B bg
  have pEq t : coordinates (pairExteriorSources (A' t) (fun _ : Fin 1=>B' t)) (γ t) =
      orthogonalResidual (fun i=>W (f t) (p2 i)) (h2 t) (coordinates (fun i=>Z (f t) (src i)) (γ t)) := by
    rw [weighted_projection_residual_commute]
    unfold A' B'
    rw [mapEq (fun D=>orthogonalResidual (fun j=>W (f t) (p2 j)) (h2 t) (Z (f t) D))]
  obtain ⟨drop,old⟩ := second_macro_ready_for_third (fun t i=>Z (f t) (A i)) (fun t=>Z (f t) B)
    A' B' (fun t=>Pold (μ t)) e (fun t=>α (μ t)) θ (fun t i=>inv (f t) (A i)) γ
    (fun t=>w (μ t)) (fun t=>inv (f t) B) rW (fun t=>s (f t)) (fun t=>LA (μ t)) (fun t=>aFirst (μ t))
    K c cA (v (A 0)) (v B) (fun t=>w0 (μ t)) (fun t=>up _ _) r0 (fun t i=>up _ _)
    (fun t i=>αp (μ t) i) (fun t=>αm (μ t)) γ0 γ1 (fun t i=>by
      have H := (θB t i).1
      have M := αp (μ t) i
      grind only) θB γA γB rL cp cAp vp perp (fun t=>AwgnFieldToolkit.le_of_lt (sp _))
    (fun t=>LA0 (μ t)) (fun t=>aFirst0 (μ t)) (ML _ _ aFirstL)
    (fun t i=>LAB (μ t) i) (ML _ _ oldSmall) K0 cap3 sL sB eL
    (fun j=>projL _ (ag 0) _ (fun j=>FL _ _ (normL _ (ag 0) j)) j)
    (fun j=>projL _ (ag 1) (fun j=> -(cA*v (A 0) j)) (fun j=>by rw [←op j];exact FL _ _ (normL _ (ag 1) j)) j)
    (fun j=>FL _ _ (normL _ bg j)) (projL _ bg _ (fun j=>FL _ _ (normL _ bg j)))
    (ML _ _ wL) (FL _ _ binv) (fun j=>ML _ _ (oldL j)) F1 (fun t=>by rw [pEq]; exact e0 t)
    (fun t=>errFirst (μ t))
  refine ⟨μ,σ,mus,ss,l,p2,pOwn,pCover,pi,h2,γ,θ,rW,a,γ0,γ1,θB,r0,γA,γB,rL,sL,a0,aL,e,q,eL,qL,e0,q0,?_,?_,
    fun t=>(errors t D dg da db).1,fun t=>(errors t D dg da db).2,rule⟩
  · intro j
    simpa only [pEq, f, src, pairExteriorSources] using drop j
  · intro i j
    simpa only [mapEq, f, src, pairExteriorSources] using old i j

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
