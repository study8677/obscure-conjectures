import AWGNSecondBoundaryLinkedSubsequence
import AWGNThirdBoundaryEnlargedFrame
import AWGNThirdBoundaryPhysicalClose
import AWGNInteriorPrimaryRateRoom

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm basisVec coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 3900000 in
theorem physical_first_opposing_boundary_raw_dispatch {m n r k : Nat}
    (W : Nat→Fin n→Fin (n+3)→R) (Z : Nat→CentroidBlock m→Fin (n+3)→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A Bx : Fin 2→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : good (Bx 0))
    (Bd : ∀ i,(Bx 0)≠A i)
    (s : Nat→R) (K H Q S G : R) (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t)
    (v : CentroidBlock m→Fin (n+3)→R) (ω : CentroidBlock m→R)
    (cA : R) (cAp : 0<cA) (op : ∀ j,v (A 1) j= -(cA*v (A 0) j))
    (vp : 0<dot (v (A 0)) (v (A 0))) (qp : 0<dot (v (Bx 0)) (v (Bx 0)))
    (perp : dot (v (A 0)) (v (Bx 0))=0)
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
    (F : Fin k→CentroidBlock m) (z : Fin k→Fin (n+3)→R)
    (dg : good (Bx 1)) (fg : ∀ i,good (F i))
    (da : ∀ j,(Bx 1)≠A j) (db : (Bx 1)≠(Bx 0)) (fa : ∀ i j,F i≠A j) (fb : ∀ i,F i≠(Bx 0))
    (Rot : FixedOrthogonalMap (n+3)) (rot : ∀ i,Rot.run (Wlim i)=basisVec (Fin.castAdd 3 i))
    (eh : ∀ i : Fin n,Rot.run (v (A 0)) (Fin.castAdd 3 i)=0)
    (qh : InCommonNormalPlane (Rot.run (v (A 0))) (Rot.run (v (Bx 0))))
    (xh : InCommonNormalPlane (Rot.run (v (A 0))) (Rot.run (v (Bx 1))))
    (dx : 0<dot (v (Bx 1)) (v (Bx 1))) (qx : dot (v (Bx 0)) (v (Bx 1))=0)
    (zh : ∀ i,InCommonNormalPlane (Rot.run (v (A 0))) (Rot.run (z i)))
    (zq : ∀ i,dot (v (Bx 0)) (z i)=0) (zx : ∀ i,dot (v (Bx 1)) (z i)≤0)
    (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (z i j))
    (d0 : ω (Bx 1)=0)
    (og : ∀ i,good (o i)) (AD : ∀ i j,A i=A j→i=j)
    (αp : ∀ t i,0<α t i) (wL : RealConverges w 0) (K0 : 0≤K)
    (aFirst : Nat→R) (aFirst0 : ∀ t,0≤aFirst t) (aFirstL : RealConverges aFirst 0)
    (Bnorm : ∀ i,dot (Wlim i) (v (Bx 0))=0) (B0 : ω (Bx 0)=0)
    (ainj : ∀ i j,fourSource A Bx i=fourSource A Bx j→i=j)
    (mass : ∀ D,good D→ω D+coordSize (v D)=1)
    (fdb : ∀ i,F i≠Bx 1) : 
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    let Uold := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
    let Pold := fun t=>orthogonalResidual (fun i=>W (τ t) (p i)) (hp t) (Uold t)
    (∀ t,dot (orthogonalResidual (fun i=>W (τ t) (p i)) (hp t) (Z (τ t) (A 0))) (Pold t)=0) →
    (∀ j,RealConverges (fun t=>w t*Pold t j) (-(c*v (Bx 0) j))) →
    (∀ t,dot (Uold t) (Z (τ t) (Bx 0))≤K) →
    (∀ t,realAbs (dot (Uold t) (Z (τ t) (Bx 0))-dot (Pold t) (Z (τ t) (Bx 0)))≤aFirst t*(K-dot (Uold t) (Z (τ t) (Bx 0)))) →
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ ψ : Nat→Nat, StrictSteps ψ ∧
      ((∃ γ : Nat→Fin 3→R, (∀ t i,0≤γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
        ∃ C : Fin (k+1)→Fin (k+1)→R,(∀ i j,0≤C i j) ∧
        let src := pairExteriorSources A (fun _ : Fin 1=>Bx 0)
        let M : Nat→Fin (k+1)→Fin (n+3)→R := fun t=>Fin.cases
          (coordinates (fun i=>Z (ψ t) (src i)) (γ t)) (fun i=>Z (ψ t) (F i))
        ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (C i j)) ∨
       (∃ γ : Nat→Fin 4→R, (∀ t i,0≤γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
        (∀ i j,RealConverges (fun t=>Z (ψ t) (F i) j) 0) ∧
        ∀ i,RealConverges (fun t=>dot (coordinates (fun j=>Z (ψ t) (fourSource A Bx j)) (γ t))
          (Z (ψ t) (F i))) 0)) := by
  intro inv Uold Pold ex pl cap er invL normL
  obtain ⟨μ,σ,mus,ss,l,p2,pOwn,pCover,pi,h2,γ,θ,rW,a,γ0,γ1,θB,rp,γA,γB,rL,sL,a0,aL,e,q,eL,qL,
    ez,qz,drop,old,mcap,mer,rule⟩ :=
    physical_second_boundary_linked_subsequence W Z o good A (Bx 0) ag bg Bd s K H Q S G frame sp
      v ω cA cAp op vp qp perp τ τs p po hp α LA w α0 αm LA0 LAB oldSmall w0 c cp Wlim WL
      (Bx 1) F z dg fg da db fa fb Rot rot eh qh xh dx qx zh zq zx fL d0 og AD αp wL K0
      aFirst aFirst0 aFirstL Bnorm B0 ex pl cap er invL normL
  let compose (f g : Nat→Nat) := fun t=>f (g t)
  have comp (f g : Nat→Nat) (fs : StrictSteps f) (gs : StrictSteps g) : StrictSteps (compose f g) := fun t=>by
    have M := AwgnBisection.strict_steps_mono f fs (g t+1) (g (t+1)) (gs t)
    exact Nat.lt_of_lt_of_le (fs (g t)) M
  let ψ := compose τ (compose μ σ)
  have ψs : StrictSteps ψ := comp _ _ τs (comp _ _ mus ss)
  let ψ₀ := compose μ σ
  have ψ₀s : StrictSteps ψ₀ := comp _ _ mus ss
  have ψeq t : ψ t=τ (μ (σ t)) := rfl
  have ψL (X : Nat→R) (x : R) (H : RealConverges X x) := limit_along_strict_steps X x H ψ ψs
  have SL (X : Nat→R) (x : R) (H : RealConverges X x) := limit_along_strict_steps X x H σ ss
  have PL (X : Nat→R) (x : R) (H : RealConverges X x) := limit_along_strict_steps X x H ψ₀ ψ₀s
  rcases rule with ⟨Cl,C0,he⟩|⟨c2,c2p,w2L,p2L,Z0⟩
  · refine ⟨ψ,ψs,Or.inl ⟨fun t=>γ (σ t),fun t i=>AwgnFieldToolkit.le_of_lt (γ0 _ _),fun t=>γ1 _,Cl,C0,?_⟩⟩
    exact he
  · let W' := fun t=>W (ψ t)
    let Z' := fun t=>Z (ψ t)
    let s' := fun t=>s (ψ t)
    let frame' := physical_mixed_frame_tail_reindex Z W o good s K H Q S G ψ ψs frame
    let P2 := fun t=>orthogonalResidual (fun i=>W' t (p2 i)) (h2 (σ t))
      (coordinates (fun i=>Z' t (pairExteriorSources A (fun _ : Fin 1=>Bx 0) i)) (γ (σ t)))
    let w2 := fun t=>compactSiteWeight (fun _ : Fin 1=>P2 t) 0
    let norm2 := fun j=> -(c2*v (Bx 1) j)
    have norm2Def : norm2=(fun j=>(-c2)*v (Bx 1) j) := by funext j;dsimp [norm2];grind only
    have normal (x : Fin (n+3)→R) (hn : ∀ i : Fin n,Rot.run x (Fin.castAdd 3 i)=0) (i : Fin n) :
        dot (Wlim i) x=0 := by
      rw [←Rot.dot_preserve,rot,dot_comm,basis_dot,hn]
    have norm2Perp i : dot (Wlim i) norm2=0 := by
      rw [norm2Def,dot_scale_right_real,normal _ xh.1,AwgnFieldToolkit.mul_zero]
    have nn (q : Fin (n+3)→R) (qp : 0<dot q q) (a : R) (ap : 0<a) : ∃ j,(-(a*q j))≠0 := by
      classical
      by_cases H : ∃ j,(-(a*q j))≠0
      · exact H
      · have E : q=(fun _=>0) := by
          funext j
          have Z : -(a*q j)=0 := Classical.byContradiction (fun h=>H ⟨j,h⟩)
          by_cases NZ : q j=0
          · exact NZ
          · by_cases G : 0<q j
            · have K := AwgnFieldToolkit.mul_pos ap G
              grind only
            · have G' : 0< -(q j) := by grind only
              have K := AwgnFieldToolkit.mul_pos ap G'
              grind only
        have J : dot q q=0 := by rw [E]; exact AwgnFieldProjection.dot_zero_right _
        grind only
    let bg' : ∀ i,good (Bx i) := Fin.cases bg (fun i=>by
      have E : i.succ=(1:Fin 2) := Fin.ext (by have H:=i.isLt;change i.val+1=1;omega)
      rw [E];exact dg)
    let U3 := fun t=>coordinates (pairExteriorSources (fun i=>Z' t (A i)) (fun _ : Fin 1=>Z' t (Bx 0))) (γ (σ t))
    have UE t : (fun i=>Z' t (pairExteriorSources A (fun _ : Fin 1=>Bx 0) i)) =
        pairExteriorSources (fun i=>Z' t (A i)) (fun _ : Fin 1=>Z' t (Bx 0)) := by
      funext i
      exact Fin.addCases (m:=2) (n:=1) (fun i=>by simp only [pairExteriorSources_left])
        (fun i=>by simp only [pairExteriorSources_right]) i
    have PE t : P2 t=orthogonalResidual (fun i=>W' t (p2 i)) (h2 (σ t)) (U3 t) := by
      unfold P2 U3
      rw [UE]
    obtain ⟨l4,p4,ρ,own,inj,cover,prev,h4,AL,BL,PN⟩ := third_boundary_enlarged_frame W' Wlim
      (fun i j=>ψL _ _ (WL i j)) Z' o good s' K H Q S G frame' p2 A Bx (fun t=>h2 (σ t))
      pOwn ag bg' (fun t=>γ (σ t)) w2 (fun i=>v (A i)) (fun i=>v (Bx i)) norm2 norm2Perp
      (fun i j=>ψL _ _ (normL _ (ag i) j)) (fun i j=>ψL _ _ (normL _ (bg' i) j))
      (fun j=>by
        change RealConverges (fun t=>w2 t*orthogonalResidual (fun i=>W' t (p2 i)) (h2 (σ t)) (U3 t) j) (norm2 j)
        simp only [←PE]
        exact p2L j)
    let oldA := fun t i=>orthogonalResidual (fun j=>W' t (p j)) (hp (ψ₀ t)) (Z' t (A i))
    let newA := fun t i=>orthogonalResidual (fun j=>W' t (p4 j)) (h4 t) (Z' t (A i))
    let E := fun t j=>inv (ψ t) (A 0)*oldA t 0 j
    have oldpi : ∀ i j,p i=p j→i=j := independent_pullback_indices_injective (W' 0) p (hp (ψ₀ 0))
    have oldNormal (j : Fin n) : dot (Wlim j) (fun i=> -(c*v (Bx 0) i))=0 := by
      rw [show (fun i=> -(c*v (Bx 0) i))=(fun i=>(-c)*v (Bx 0) i) by funext i;grind only,
        dot_scale_right_real,Bnorm,AwgnFieldToolkit.mul_zero]
    obtain ⟨_,oldProj⟩ := physical_union_normalized_limits W' Wlim (fun i j=>ψL _ _ (WL i j)) Z' o good
      s' K H Q S G frame' p p oldpi (fun i=>⟨i,rfl⟩) (fun t=>hp (ψ₀ t)) (fun t=>hp (ψ₀ t))
      (fun t=>Uold (ψ₀ t)) (fun t=>w (ψ₀ t)) (fun j=> -(c*v (Bx 0) j)) oldNormal
      (fun j=>PL _ _ (pl j))
    have AoldL i j : RealConverges (fun t=>inv (ψ t) (A i)*oldA t i j) (v (A i) j) :=
      oldProj _ (ag i) _ (fun j=>ψL _ _ (normL _ (ag i) j)) j
    have sr i : RealConverges (fun t=>s' t/inv (ψ t) (A i)) 0 := by
      have EQ : (fun t=>s' t/inv (ψ t) (A i))=(fun t=>s' t*centroidRawProfile (Z' t (A i))) := by
        funext t
        have H : inv (ψ t) (A i)*centroidRawProfile (Z' t (A i))=1 := compact_weight_profile_mass _ _
        have PP : 0<inv (ψ t) (A i) := compact_weight_positive _ _
        have T := AwgnFieldToolkit.div_mul_cancel (a := s' t) (show inv (ψ t) (A i)≠0 from by grind only)
        grind only
      rw [EQ]
      exact frame'.1 _ (ag i)
    have OL j : RealConverges (fun t=>E t j) (v (A 0) j) := AoldL 0 j
    have O t : dot (E t) (Pold (ψ₀ t))=0 := by
      change dot (fun j=>inv (ψ t) (A 0)*oldA t 0 j) (Pold (ψ₀ t))=0
      rw [dot_scale_left_real]
      have H := ex (ψ₀ t)
      change dot (oldA t 0) (Pold (ψ₀ t))=0 at H
      rw [H,AwgnFieldToolkit.mul_zero]
    have Pmix t : Pold (ψ₀ t)=coordinates (oldA t) (α (ψ₀ t)) := by
      change orthogonalResidual (fun i=>W' t (p i)) (hp (ψ₀ t))
        (coordinates (fun i=>Z' t (A i)) (α (ψ₀ t)))=_
      rw [weighted_projection_residual_commute]
    obtain ⟨_,buf⟩ := interior_primary_pair_rate_room oldA newA (fun t=>Pold (ψ₀ t)) E
      (fun t=>α (ψ₀ t)) (fun t i=>inv (ψ t) (A i)) (fun t=>w (ψ₀ t)) s'
      (fun i=>v (A i)) (fun j=> -(c*v (Bx 0) j)) cA
      (fun t=>w0 _) (fun t i=>compact_weight_positive _ _) (fun t i=>αp _ _) (fun t=>αm _)
      cAp op vp (nn _ qp _ cp) AoldL AL (fun j=>PL _ _ (pl j)) OL Pmix O sr
    have aNeg : dot (v (A 0)) (v (A 1))<0 := by
      have E : v (A 1)=(fun j=>(-cA)*v (A 0) j) := by funext j;rw [op];grind only
      rw [E,dot_scale_right_real]
      have H := AwgnFieldToolkit.mul_pos cAp vp
      grind only
    have aOrt (x : Fin (n+3)→R) (X : dot x (v (A 0))=0) (i : Fin 2) : dot x (v (A i))=0 := by
      refine Fin.cases X (fun j=>?_) i
      have I : j.succ=(1:Fin 2) := Fin.ext (by have H:=j.isLt;change j.val+1=1;omega)
      rw [I,show v (A 1)=(fun j=>(-cA)*v (A 0) j) by funext j;rw [op];grind only,
        dot_scale_right_real,X,AwgnFieldToolkit.mul_zero]
    have dOrt : dot (v (Bx 1)) (v (A 0))=0 := by
      have H := xh.2
      rw [Rot.dot_preserve] at H
      simpa only [dot_comm] using H
    have bOrt : dot (v (Bx 0)) (v (A 0))=0 := by rwa [dot_comm]
    have det : 0<dot (v (Bx 0)) (v (Bx 0))*dot (v (Bx 1)) (v (Bx 1))-
       dot (v (Bx 0)) (v (Bx 1))*dot (v (Bx 0)) (v (Bx 1)) := by
      rw [qx,AwgnFieldToolkit.zero_mul]
      have J := AwgnFieldToolkit.mul_pos qp dx
      grind only
    let finR := fun t j=>inv (ψ t) (Bx 1)*
      orthogonalResidual (fun i=>W' t (p4 i)) (h4 t) (Z' t (Bx 1)) j
    have F0 i j : RealConverges (fun t=>Z' t (F i) j) 0 := by
      have G := ψL _ _ (fL i j)
      simpa only [Z0 i] using G
    have Fdis i (j : Fin 4) : F i≠fourSource A Bx j := by
      refine Fin.addCases (m:=2) (n:=2) (fun j=>?_) (fun j=>?_) j
      · simpa only [fourSource_left] using fa i j
      · rw [fourSource_right]
        refine Fin.cases (fb i) (fun j=>?_) j
        have J : j.succ=(1:Fin 2) := Fin.ext (by have H:=j.isLt;change j.val+1=1;omega)
        rw [J]
        exact fdb i
    have dL := invL (Bx 1) dg
    rw [d0] at dL
    obtain ⟨ν,νs,g,g0,g1,out⟩ := physical_third_boundary_raw_scores W' Wlim (fun i j=>ψL _ _ (WL i j))
      Z' o good A Bx ag bg' ainj p4 ρ inj own cover h4 s' K H Q S G (fun t=>sp _) frame'
      P2 E (fun t=>q (σ t)) finR (fun t=>θ (σ t)) (fun t=>α (ψ₀ t)) (fun t=>γ (σ t))
      (fun t=>rW (σ t)) (fun t=>w (ψ₀ t)) w2 (fun t=>a (σ t)) c cA c2 (fun i=>v (A i)) (fun i=>v (Bx i))
      (fun t=>w0 _) (fun t=>compact_weight_positive _ _) (fun t=>rp _)
      (fun t i=>by have H:=(θB (σ t) i).1;have K:=αp (ψ₀ t) i;change 0<θ (σ t) i;change α (μ (σ t)) i/2≤θ (σ t) i at H;change 0<α (μ (σ t)) i at K;grind only)
      (fun t i=>αp _ _) (fun t i=>γ0 _ _) (fun t=>γ1 _) (fun t i=>(θB _ _).1)
      (fun t i=>γA _ _) (fun t=>γB _) cp cAp c2p (nn _ dx _ c2p)
      Rot rot eh vp qh xh det aNeg (aOrt _ bOrt) (aOrt _ dOrt) OL (fun j=>SL _ _ (qL j)) (BL 1)
      w2L p2L (fun j=>SL _ _ (drop j)) (fun i=>SL _ _ (sL i)) (fun t=>a0 _) (SL _ _ aL)
      (fun t D=>inv (ψ t) D) ω v (fun t D=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
      (fun D dg=>ψL _ _ (invL D dg)) (fun D dg j=>ψL _ _ (normL D dg j)) mass F fg Fdis F0
      AL BL (ψL _ _ dL) (fun j=>ψL _ _ (normL _ dg j)) PN (SL _ _ rL) buf
      (fun i j=>by
        have H := SL _ _ (old i j)
        change RealConverges (fun t=>s' t*s' t*zeroSelfDeficit
          (fun q=>Z' t (pairExteriorSources A (fun _ : Fin 1=>Bx 0) q)) K i j*γ (σ t) j/γ (σ t) i) 0 at H
        simpa only [UE] using H)
      (fun t=>by
        have H := mer (σ t)
        change realAbs (dot (coordinates (fun i=>Z' t (pairExteriorSources A (fun _ : Fin 1=>Bx 0) i)) (γ (σ t))) (Z' t (Bx 1))-
          dot (P2 t) (Z' t (Bx 1)))≤a (σ t)*(K-dot (coordinates
            (fun i=>Z' t (pairExteriorSources A (fun _ : Fin 1=>Bx 0) i)) (γ (σ t))) (Z' t (Bx 1))) at H
        simpa only [UE] using H)
    exact ⟨compose ψ ν,comp _ _ ψs νs,Or.inr ⟨g,g0,g1,fun i j=>limit_along_strict_steps _ _ (F0 i j) ν νs,out⟩⟩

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
