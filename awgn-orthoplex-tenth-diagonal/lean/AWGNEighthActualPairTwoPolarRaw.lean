import AWGNEighthPhysicalFourInteriorResult
import AWGNPhysicalOppositePairSetupFour
import AWGNEighthFirstOpposingBoundaryDispatch
import AWGNEighthNonacutePolarBoundary
import AWGNActualPairTwoPolarCompact
import AWGNFourInteriorPhysicalUtilities
import AWGNFirstOpposingBoundaryRawDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent basisVec)
open AwgnFieldToolkit (mul_nonneg le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 5400000 in
theorem eighth_actual_pair_two_polar_raw_dispatch {m n k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (o : Fin n→CentroidBlock m) (A : Fin 2→CentroidBlock m)
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (good : CentroidBlock m→Prop)
    (og : ∀ i,good (o i)) (ag : ∀ i,good (A i))
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t) (K0 : 0≤K) (Qp : 0<Q)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+4)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D,good D→RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D,good D→∀ j,RealConverges (fun t=>w t D*Z t D j) (v D j))
    (mass : ∀ D,good D→ω D+coordSize (v D)=1)
    (az : ∀ i,ω (A i)=0) (opp : dot (v (A 1)) (v (A 0))<0)
    (cc : R) (ccp : 0<cc) (oppC : ∀ j,v (A 1) j= -(cc*v (A 0) j))
    (B : Fin 2→CentroidBlock m) (srcInj : ∀ i j,fourSource A B i=fourSource A B j→i=j) (F : Fin k→CentroidBlock m) (f : Fin k→Fin (n+4)→R)
    (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (Bd : ∀ i j,B i≠A j) (Fd : ∀ i j,F i≠A j) (FB : ∀ i j,F i≠B j)
    (bz : ∀ i,ω (B i)=0) (fp : ∀ i,0<ω (F i))
    (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j))
    (AorthB : ∀ i,dot (v (A 0)) (v (B i))=0)
    (AorthF : ∀ i,dot (v (A 0)) (f i)=0)
    (cross : dot (v (B 0)) (v (B 1))≤0)
    (det : 0<dot (v (B 0)) (v (B 0))*dot (v (B 1)) (v (B 1))-
      dot (v (B 0)) (v (B 1))*dot (v (B 0)) (v (B 1))) :
    ∃ ψ : Nat→Nat,StrictSteps ψ ∧ ∃ a : Nat,∃ src : Fin (a+1)→CentroidBlock m,
      (∀ i,∃ j,src i=fourSource A B j) ∧ ∃ g : Nat→Fin (a+1)→R,
        (∀ t i,0≤g t i) ∧ (∀ t,finSum (g t)=1) ∧
        let U := fun t=>coordinates (fun j=>Z (ψ t) (src j)) (g t)
        TargetMacroLimitEdges k U (fun t i=>Z (ψ t) (F i)) := by
  have frameCopy := frame
  obtain ⟨shr,s0,H0,_,S0,G0,_,_,_,_,_,gc,xc,sm,gs,xs,cap⟩ := frameCopy
  let gRaw := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
  have gRawP t D : 0<gRaw t D := compact_weight_positive _ _
  have gRawL (D) (dg : good D) : RealConverges (fun t=>gRaw t D) (ω D) ∧
      (∀ j,RealConverges (fun t=>gRaw t D*Z t D j) (v D j)) :=
    inverse_profile_preserves_limits (fun t (_ : Fin 1)=>Z t D) (fun t=>w t D) 0 _ _
      (fun t=>w0 t D) (wl D dg) (vl D dg) (mass D dg)
  obtain ⟨J,r,p,po,pc,h,α,LA,α0,α1,la0,bal,budget,Rot,a,b,Rbase,a0,b0,al,orth,rl,norm,pown,Ucap,Err,Ax,br⟩ :=
    physical_opposite_pair_owner_setup_four W W0 hW WL o A Z good og ag s K H Q S G s0 H0 Qp S0 G0
      gRaw ω v (fun t D=>le_of_lt (gRawP t D)) (fun D dg=>(gRawL D dg).1)
      (fun D dg=>(gRawL D dg).2) mass az opp shr gc xc sm gs xs cap
  let ZJ := fun t=>Z (t+J)
  let U := fun t=>coordinates (fun i=>ZJ t (A i)) (α t)
  let P := fun t=>orthogonalResidual (fun i=>W (t+J) (p i)) (h (t+J)) (U t)
  let Rm := fun t j=>gRaw (t+J) (A 0)*orthogonalResidual (fun i=>W (t+J) (p i)) (h (t+J)) (ZJ t (A 0)) j
  let g := fun t D=>compactSiteWeight (fun _ : Fin 1=>ZJ t D) 0
  have gpos t D : 0<g t D := compact_weight_positive _ _
  have JL (X : Nat→R) (x : R) (H : RealConverges X x) := convergence_after_common_tail _ _ H J
  have gL (D) (dg : good D) : RealConverges (fun t=>g t D) (ω D) ∧
      (∀ j,RealConverges (fun t=>g t D*ZJ t D j) (v D j)) :=
    inverse_profile_preserves_limits (fun t (_ : Fin 1)=>ZJ t D) (fun t=>w (t+J) D) 0 _ _
      (fun t=>w0 (t+J) D) (JL _ _ (wl D dg)) (fun j=>JL _ _ (vl D dg j)) (mass D dg)
  obtain ⟨σ,ss,L,vM,L0,cL,vL,cmass,plane⟩ := opposite_owner_macro_compact_plane_four U P Rm
    (fun t=>W (t+J)) (fun t i=>ZJ t (o i)) W0 (fun i=>v (o i))
    (fun t i=>g t (o i)) (fun i=>ω (o i)) a b K (fun i=>∃ j,o i=A j) Rot (v (A 0))
    Rbase (fun i j=>JL _ _ (WL i j)) al b0 pown (fun t i _=>gpos t _)
    (fun i _=>(gL _ (og i)).1) (fun i _=>br _ (og i)) (fun i _ j=>(gL _ (og i)).2 j)
    (fun t i no=>Ucap t _ (og i) (fun j E=>no ⟨j,E⟩))
    (fun t i no=>Err t _ (og i) (fun j E=>no ⟨j,E⟩))
    (fun t i no=>Ax t i (fun j E=>no ⟨j,E⟩)) rl orth
  let pw := fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0
  have SL (X : Nat→R) (x : R) (H : RealConverges X x) := limit_along_strict_steps X x H σ ss
  have pf i j : RealConverges (fun t=>ZJ (σ t) (F i) j) (f i j) := SL _ _ (JL _ _ (fl i j))
  have pl i : RealConverges (fun t=>g (σ t) (B i)) 0 := by
    have H := (gL (B i) (bg i)).1
    rw [bz] at H
    exact SL _ _ H
  have pL i j : RealConverges (fun t=>g (σ t) (B i)*ZJ (σ t) (B i) j) (v (B i) j) :=
    SL _ _ ((gL _ (bg i)).2 j)
  have N D (dg : good D) i : dot (W0 i) (v D)=0 := by
    rw [←Rot.dot_preserve,Rbase,dot_comm,basis_dot,norm _ dg]
  have fN i j : dot (W0 j) (f i)=0 := by
    have E a : v (F i) a=ω (F i)*f i a :=
      limit_unique _ _ _ (vl _ (fg i) a) (limit_mul _ _ _ _ (wl _ (fg i)) (fl i a))
    have X := N _ (fg i) j
    rw [funext E,dot_scale_right_real] at X
    have L := AwgnFieldToolkit.div_mul_cancel (a:=1) (show ω (F i)≠0 by have H:=fp i;grind only)
    have G := congrArg (fun t:R=>(1/ω (F i))*t) X
    grind only
  have ppos D (dg : good D) (Dz : ω D=0) : 0<dot (v D) (v D) := by
    apply centroid_heavy_self_positive
    have M := mass D dg
    rwa [Dz,AwgnFieldToolkit.zero_add] at M
  let τ := fun t=>σ t+J
  have st : StrictSteps τ := fun t=>Nat.add_lt_add_right (ss t) J
  have comp (u v : Nat→Nat) (us : StrictSteps u) (vs : StrictSteps v) : StrictSteps (fun t=>u (v t)) := fun t=>by
    have M := AwgnBisection.strict_steps_mono u us (v t+1) (v (t+1)) (vs t)
    exact Nat.lt_of_lt_of_le (us (v t)) M
  have subA i : ∃ j,A i=fourSource A B j := ⟨Fin.castAdd 2 i,(fourSource_left A B i).symm⟩
  have mN i : dot (W0 i) vM=0 := by
    rw [←Rot.dot_preserve,Rbase,dot_comm,basis_dot,plane.1]
  have mA : dot (v (A 0)) vM=0 := by have H:=plane.2;rwa [Rot.dot_preserve] at H
  have w0' t : 0≤pw t := le_of_lt (compact_weight_positive _ _)
  have wi0 : CoordinateIndependent W0 := by
    have HI : CoordinateIndependent (fun i=>Rot.run (W0 i)) := by
      rw [funext Rbase]
      exact indexed_basis_head_independent
    intro c H i
    apply HI c _ i
    have H0 : coordinates W0 c=(fun _=>0) := funext H
    have E := congrArg Rot.run H0
    rw [fixed_orthogonal_map_coordinates,fixed_orthogonal_map_zero] at E
    exact congrFun E
  have vB i : dot vM (v (B i))≤0 :=
      compact_polar_from_relative_scores (fun t=>U (σ t)) (fun t=>P (σ t))
        (fun t=>ZJ (σ t) (B i)) pw (fun t=>g (σ t) (B i)) (fun t=>a (σ t)) K L 0
        vM _ cL (pl i) (by grind only) w0' (fun t=>le_of_lt (gpos _ _)) (SL _ _ al)
        vL (pL i) (fun t=>Ucap _ _ (bg i) (Bd i)) (fun t=>Err _ _ (bg i) (Bd i))
  have bF i j : dot (v (B i)) (f j)≤0 :=
      projected_polar_from_diverging_anchor (fun t=>ZJ (σ t) (B i)) (fun t=>ZJ (σ t) (F j))
        (fun t=>g (σ t) (B i)) _ _ K (fun t=>le_of_lt (gpos _ _)) (pl i)
        (pL i) (pf j) (fun t=>cap _ _ _ (bg i) (fg j) (Ne.symm (FB j i)))
  obtain ⟨Head,HeadI,headN⟩ : ∃ E : Fin (n+1)→Fin (n+4)→R,CoordinateIndependent E ∧
      ∀ x : Fin (n+4)→R,(∀ j,dot (W0 j) x=0)→dot (v (A 0)) x=0→∀ j,dot (E j) x=0 := by
    have H := one_extra_reference_for_normal_compression (n:=n) (d:=3) W0 (v (A 0)) wi0
      (ppos _ (ag 0) (az 0)) (N _ (ag 0))
    exact ⟨_,H.1,H.2⟩
  have UF i : RelativeScoreTail (fun t=>dot (U (σ t)) (ZJ (σ t) (F i)))
      (fun t=>dot (P (σ t)) (ZJ (σ t) (F i))) K :=
    ⟨fun t=>Ucap _ _ (fg i) (Fd i),fun t=>a (σ t),fun _=>0,fun t=>a0 (σ t),fun _=>AwgnFieldToolkit.le_refl,
       SL _ _ al,limit_const 0,fun t=>by rw [AwgnFieldToolkit.add_zero];exact Err _ _ (fg i) (Fd i)⟩
  have route := single_macro_two_polar_three_space_dispatch Head HeadI (fun t=>U (σ t)) (fun t=>P (σ t))
    (fun t i=>ZJ (σ t) (F i)) L K pw vM (v (B 0)) (v (B 1)) f L0 w0' cL vL pf
    (headN _ mN mA) (headN _ (N _ (bg 0)) (AorthB 0))
    (headN _ (N _ (bg 1)) (AorthB 1)) (fun i=>headN _ (fN i) (AorthF i)) cmass
    (by rw [dot_comm];exact vB 0) (by rw [dot_comm];exact vB 1) cross (bF 0) (bF 1) det UF
  rcases route with edge|⟨Ed,Ct,Dp,Ne,sc,ls,sm⟩|⟨lz,vPos,span⟩
  · exact ⟨τ,st,1,A,subA,fun t=>α (σ t),fun t=>α0 (σ t),fun t=>α1 (σ t),edge⟩
  · exact ⟨τ,st,1,A,subA,fun t=>α (σ t),fun t=>α0 (σ t),fun t=>α1 (σ t),
      finite_selector_lift_target _ _ Ed Ct Dp Ne sc ls sm⟩
  · rw [lz] at cL
    have vF i : dot vM (f i)≤0 :=
      compact_relative_polar_with_finite _ (fun t=>P (σ t)) (fun t=>ZJ (σ t) (F i))
        pw K vM (f i) (UF i) w0' cL vL (pf i)
    have vN : ∃ j,vM j≠0 := by
      classical
      apply Classical.byContradiction
      intro H
      have Z' : vM=(fun _=>0) := by
        funext j
        by_cases z : vM j=0
        · exact z
        · exact False.elim (H ⟨j,z⟩)
      rw [Z',AwgnFieldProjection.dot_zero_right] at vPos
      grind only
    have Ls (f : Nat→R) (l : R) (h : RealConverges f l) := limit_along_strict_steps f l h τ st
    have Γp t i : 0<α (σ t) i := by
      have Bnd := bal (σ t) i
      have Q := coord_size_nonnegative (Z (τ t) (A i))
      have N := la0 (σ t)
      by_cases T : 0<α (σ t) i
      · exact T
      · have M := mul_nonneg N (show 0≤ -(α (σ t) i) by grind only)
        change 1+coordSize (Z (τ t) (A i))≤LA (σ t)*α (σ t) i at Bnd
        grind only
    have so t : dot (orthogonalResidual (fun i=>W (τ t) (p i)) (h (τ t)) (Z (τ t) (A 0))) (P (σ t))=0 := by
      have Q := orth (σ t)
      unfold Rm at Q
      rw [dot_scale_left_real] at Q
      by_cases H : dot (orthogonalResidual (fun i=>W (τ t) (p i)) (h (τ t)) (Z (τ t) (A 0))) (P (σ t))=0
      · exact H
      · have J := gRawP (τ t) (A 0)
        change gRaw (τ t) (A 0)*dot (orthogonalResidual (fun i=>W (τ t) (p i)) (h (τ t)) (Z (τ t) (A 0))) (P (σ t))=0 at Q
        by_cases Pos : 0<dot (orthogonalResidual (fun i=>W (τ t) (p i)) (h (τ t)) (Z (τ t) (A 0))) (P (σ t))
        · have S := AwgnFieldToolkit.mul_pos J Pos;grind only
        · have S := AwgnFieldToolkit.mul_pos J (show 0< -(dot (orthogonalResidual (fun i=>W (τ t) (p i)) (h (τ t)) (Z (τ t) (A 0))) (P (σ t))) by grind only)
          grind only
    rcases nonacute_two_polar_span_boundary (v (B 0)) (v (B 1)) vM cross
      (by rw [dot_comm];exact vB 0) (by rw [dot_comm];exact vB 1) vPos span
      with ⟨x,y,xp,yp,Vrel⟩|⟨E,bd⟩
    · have fB i : ∀ j,dot (v (B j)) (f i)=0 := by
        have G := strict_interior_polar_receiver_orthogonal (v (B 0)) (v (B 1)) vM (f i)
          x y xp yp Vrel (bF 0 i) (bF 1 i) (vF i)
        refine Fin.cases G.1 (fun j=>?_ )
        have J : j.succ=(1:Fin 2) := Fin.ext (by have T:=j.isLt;change j.val+1=1;omega)
        rw [J]; exact G.2
      have sourceDis i j : F i≠fourSource A B j :=
        Fin.addCases (m:=2) (n:=2) (fun j=>by simpa only [fourSource_left] using Fd i j)
          (fun j=>by simpa only [fourSource_right] using FB i j) j
      let β : Fin 2→R := Fin.cases x (fun _=>y)
      have βp i : 0<β i := Fin.cases xp (fun _=>yp) i
      obtain ⟨σ',ss',γ,γ0,γ1,H⟩ := physical_four_interior_line_scores
        (fun t=>W (τ t)) W0 (fun i j=>Ls _ _ (WL i j))
        (fun t=>Z (τ t)) o good A B ag bg srcInj (fun t=>s (τ t)) K H Q S G K0 (fun t=>sp _)
        (physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ st frame)
        p po (fun t=>h (τ t)) (fun t=>α (σ t)) (fun t=>LA (σ t)) pw (fun t=>a (σ t))
        Γp (fun t=>α1 _) (fun t=>la0 _) (fun t=>compact_weight_positive _ _) cL (fun t=>a0 _) (SL _ _ al)
        (fun t=>bal (σ t)) (SL _ _ budget)
        (fun i=>v (A i)) (fun i=>v (B i)) vM cc β ccp oppC (ppos _ (ag 0) (az 0))
        vN wi0 (N _ (ag 0)) mN (fun i=>N _ (bg i)) AorthB det βp Vrel
        (fun t=>w (τ t)) ω v (fun t=>w0 (τ t))
        (fun D dg=>Ls _ _ (wl D dg)) (fun D dg j=>Ls _ _ (vl D dg j)) mass
        F fg sourceDis f pf fN AorthF fB (fun i j=>Ls _ _ ((gRawL _ (ag i)).2 j)) pL pl vL so
        (fun t i=>Err _ _ (bg i) (Bd i))
      exact ⟨fun t=>τ (σ' t),comp _ _ st ss',3,fourSource A B,fun i=>⟨i,rfl⟩,γ,γ0,γ1,
        H⟩
    · have final : ∃ i : Fin 2,∃ b:R,0<b ∧ ∀ j,vM j= -(b*v (B i) j) := by
        rcases bd with ⟨b,bp,rel⟩|⟨b,bp,rel⟩
        · exact ⟨0,b,bp,rel⟩
        · exact ⟨1,b,bp,rel⟩
      obtain ⟨i,c,cp,rel⟩ := final
      have two : ∀ l : Fin 2, l=0 ∨ l=1 := fun l=>Fin.cases (Or.inl rfl) (fun j=>Or.inr (Fin.ext (by have J:=j.isLt;change j.val+1=1;omega))) l
      have nd : (0:Fin 2)≠1 := by decide
      let j : Fin 2 := if i=0 then 1 else 0
      have ij : i≠j := by
        by_cases H : i=0
        · simp only [j,ite_eq_left H,H];exact nd
        · simpa only [j,ite_eq_right H] using H
      let pB : Fin 2→Fin 2 := Fin.cases i (fun _=>j)
      have p0 : pB 0=i := rfl
      have p1 : pB 1=j := rfl
      have pBi (a b : Fin 2) (h : pB a=pB b) : a=b := by
        rcases two a with rfl|rfl <;> rcases two b with rfl|rfl
        · rfl
        · exact False.elim (ij h)
        · exact False.elim (ij h.symm)
        · rfl
      let Bx := fun u=>B (pB u)
      have Bi a b (h : B a=B b) : a=b := by
        have E : fourSource A B (Fin.natAdd 2 a)=fourSource A B (Fin.natAdd 2 b) := by
          simpa only [fourSource_right] using h
        have H := srcInj _ _ E
        apply Fin.ext
        have G := congrArg Fin.val H
        change 2+a.val=2+b.val at G
        omega
      have Ai a b (h : A a=A b) : a=b := by
        have E : fourSource A B (Fin.castAdd 2 a)=fourSource A B (Fin.castAdd 2 b) := by
          simpa only [fourSource_left] using h
        exact Fin.ext (congrArg (fun i : Fin 4=>i.val) (srcInj _ _ E))
      have bxi (a b : Fin 4) (h : fourSource A Bx a=fourSource A Bx b) : a=b := by
        refine Fin.addCases (m:=2) (n:=2) (fun a=>?_) (fun a=>?_) a b h
        · intro b
          refine Fin.addCases (m:=2) (n:=2) (fun b=>?_) (fun b=>?_) b
          · simp only [fourSource_left]
            intro H
            rw [Ai a b H]
          · simp only [fourSource_left,fourSource_right]
            intro H
            exact False.elim (Bd (pB b) a H.symm)
        · intro b
          refine Fin.addCases (m:=2) (n:=2) (fun b=>?_) (fun b=>?_) b
          · simp only [fourSource_left,fourSource_right]
            intro H
            exact False.elim (Bd (pB a) b H)
          · simp only [fourSource_right]
            intro H
            have J := pBi _ _ (Bi _ _ H)
            rw [J]
      have qx : dot (v (Bx 0)) (v (Bx 1))=0 := by
        change dot (v (B i)) (v (B j))=0
        rcases two i with hi|hi <;> rcases two j with hj|hj
        · exact False.elim (ij (hi.trans hj.symm))
        · rwa [hi,hj]
        · rwa [hi,hj,dot_comm]
        · exact False.elim (ij (hi.trans hj.symm))
      have zq iF : dot (v (Bx 0)) (f iF)=0 := by
        have neg := vF iF
        have rel' : vM=(fun j=>(-c)*v (Bx 0) j) := by funext j;rw [rel j];grind only
        rw [rel',dot_scale_left_real] at neg
        have non := bF i iF
        change dot (v (Bx 0)) (f iF)≤0 at non
        by_cases Z : dot (v (Bx 0)) (f iF)=0
        · exact Z
        · have P := AwgnFieldToolkit.mul_pos cp (show 0< -(dot (v (Bx 0)) (f iF)) by grind only)
          grind only
      have Bn (i0 : Fin n) : dot (W0 i0) (v (Bx 0))=0 := by
        exact N _ (bg _) i0
      obtain ⟨ψ,ψs,H⟩ := physical_first_opposing_boundary_line_dispatch W Z o good A Bx ag (bg _) (Bd _)
        s K H Q S G frame sp v ω cc ccp oppC (ppos _ (ag 0) (az 0)) (ppos _ (bg _) (bz _)) (AorthB _)
        τ st p po (fun t=>h (τ t)) (fun t=>α (σ t)) (fun t=>LA (σ t)) pw
        (fun t=>α0 _) (fun t=>α1 _) (fun t=>la0 _) (fun t=>bal _) (SL _ _ budget)
        (fun t=>compact_weight_positive _ _) c cp W0 WL F f (bg _) fg (Bd _)
        (fun eq=>ij (Bi _ _ eq).symm) Fd (fun i=>FB i _) Rot Rbase wi0 (N _ (ag 0))
        Bn (N _ (bg _)) (ppos _ (bg _) (bz _)) qx (AorthB _) fN AorthF zq (fun i=>bF _ i) fl (bz _)
        og Ai Γp cL K0 (fun t=>a (σ t)) (fun t=>a0 _) (SL _ _ al) Bn (bz _)
        bxi mass (fun i=>FB i _) so (fun j=>by change RealConverges _ (-(c*v (B i) j)); rw [←rel j]; exact vL j)
        (fun t=>Ucap _ _ (bg _) (Bd _)) (fun t=>Err _ _ (bg _) (Bd _))
        (fun D dg=>(gRawL D dg).1) (fun D dg=>(gRawL D dg).2)
      rcases H with ⟨γ,γ0,γ1,lim⟩|⟨γ,γ0,γ1,lim⟩
      · let src := pairExteriorSources A (fun _ : Fin 1=>Bx 0)
        have sub i : ∃ x,src i=fourSource A B x := Fin.addCases (m:=2) (n:=1)
          (fun i=>by simpa only [src,pairExteriorSources_left] using subA i)
          (fun i=>⟨Fin.natAdd 2 (pB 0),by change pairExteriorSources A (fun _ : Fin 1=>Bx 0) (Fin.natAdd 2 i)=_; rw [pairExteriorSources_right,fourSource_right]⟩) i
        exact ⟨ψ,ψs,2,src,sub,γ,γ0,γ1,lim⟩
      · have sub i : ∃ j,fourSource A Bx i=fourSource A B j := Fin.addCases (m:=2) (n:=2)
          (fun i=>⟨Fin.castAdd 2 i,by rw [fourSource_left,fourSource_left]⟩)
          (fun i=>⟨Fin.natAdd 2 (pB i),by rw [fourSource_right,fourSource_right]⟩) i
        exact ⟨ψ,ψs,3,fourSource A Bx,sub,γ,γ0,γ1,lim⟩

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
