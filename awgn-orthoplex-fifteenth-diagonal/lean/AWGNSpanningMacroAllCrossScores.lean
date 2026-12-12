import AWGNSpanningMacroOwnScores

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt div_mul_cancel)
open AwgnBisection (StrictSteps)

theorem physical_frame_sync_strict {m n d : Nat}
    (Z : Nat→CentroidBlock m→Fin d→R) (W : Nat→Fin n→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R)
    (frm : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (σ : Nat→Nat) (ss : StrictSteps σ) :
    PhysicalMixedFrameTail (fun t=>Z (σ t)) (fun t=>W (σ t)) o good (fun t=>s (σ t)) K H Q S G := by
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,hi,⟨W0,WL⟩,own,eq,coarse,xc,sm,sharp,xy,cap⟩ := frm
  have L (X : Nat→R) (v : R) (h : RealConverges X v) := limit_along_strict_steps X v h σ ss
  exact ⟨fun D dg=>L _ _ (shr D dg),fun t=>s0 _,H0,Q0,S0,G0,og,fun t=>hi _,
    ⟨W0,fun i j=>L _ _ (WL i j)⟩,fun t=>own (σ t),fun t=>eq (σ t),
    fun t=>coarse (σ t),fun t=>xc (σ t),fun t=>sm (σ t),fun t=>sharp (σ t),
    fun t=>xy (σ t),fun t=>cap (σ t)⟩

set_option maxHeartbeats 3100000 in
theorem physical_finite_receiver_in_spanning_singular_family {m n q : Nat} (a : Fin q→Nat)
    (W : Nat→Fin n→Fin (n+3)→R) (W0 : Fin n→Fin (n+3)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+3)→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (s : Nat→R) (K H Q S G : R)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : (i : Fin q)→Fin (a i+1)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (v : CentroidBlock m→Fin (n+3)→R) (ω : CentroidBlock m→R)
    (l : (i : Fin q)→Fin (a i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (az : ∀ i j,ω (A i j)=0)
    (pick : Fin 3→Sigma (fun i : Fin q=>Fin (a i+1)))
    (eind : CoordinateIndependent (fun i=>v (A (pick i).1 (pick i).2)))
    (F : CentroidBlock m) (fg : good F) (fd : ∀ i j,A i j≠F) (fp : 0<ω F)
    (f : Fin (n+3)→R) (fL : ∀ j,RealConverges (fun t=>Z t F j) (f j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    f=(fun _=>0) := by
  intro inv wl vl
  obtain ⟨shr,s0,H0,Q0,S0,G0,og,hi,_,own,eq,coarse,xc,sm,sharp,xy,cap⟩ := frame
  have norm D (dg : good D) i : dot (W0 i) (v D)=0 := by
    have mm : RealConverges (fun t=>inv t D*centroidRawProfile (Z t D)) 1 := by
      have E : (fun t=>inv t D*centroidRawProfile (Z t D))=(fun _=>1) := funext (fun _=>compact_weight_profile_mass _ _)
      rw [E];exact limit_const 1
    have rearr (q s a b : R) : (q*s)*a*b=q*(s*b)*a := by grind only
    exact normalized_physical_owner_orthogonality W W0 WL (fun t j=>centroidRawProfile (Z t (o j))) s Q
      (fun i=>shr _ (og i)) (fun t=>Z t D) (fun t=>inv t D) (fun t=>centroidRawProfile (Z t D)) (v D) 1
      (fun t=>le_of_lt (compact_weight_positive _ _)) mm (vl D dg)
      (fun t j=>by rw [←rearr Q (s t) (centroidRawProfile (Z t D)) (centroidRawProfile (Z t (o j)))];exact xc t D dg j) i
  have fV : v F=(fun j=>ω F*f j) := funext (fun j=>
    limit_unique _ _ _ (vl F fg j) (limit_mul _ _ _ _ (wl F fg) (fL j)))
  have fn j : dot (W0 j) f=0 := by
    have H := norm F fg j
    rw [fV,dot_scale_right_real] at H
    have A := div_mul_cancel (a:=1) (show ω F≠0 by grind only)
    have L := congrArg (fun t:R=>(1/ω F)*t) H
    grind only
  have fE i j : dot (v (A i j)) f=0 := by
    apply positive_dependency_polar_is_orthogonal (fun j=>v (A i j)) (l i) (lp i) (lz i) f
    intro j
    have w0 : RealConverges (fun t=>inv t (A i j)) 0 := by have T:=wl _ (ag i j);rwa [az] at T
    exact projected_polar_from_diverging_anchor (fun t=>Z t (A i j)) (fun t=>Z t F)
      (fun t=>inv t (A i j)) _ _ K (fun t=>le_of_lt (compact_weight_positive _ _)) w0
      (vl _ (ag i j)) fL (fun t=>cap t _ _ (ag i j) fg (fd i j))
  obtain ⟨Wo,Woo⟩ := physical_owner_orthonormal_limit W W0 WL (fun t i=>centroidRawProfile (Z t (o i))) s H
    (fun i=>shr _ (og i)) (fun t i j=>by have H:=coarse t i j;grind only)
  exact codim_three_normal_basis_polar_zero W0 (fun i=>v (A (pick i).1 (pick i).2)) f Wo Woo eind
    (fun i=>norm _ (ag _ _)) fn (fun i=>fE _ _)

set_option maxHeartbeats 4200000 in
/-- Full singular-component span forces every macro cross score and
every finite receiver score to tend to zero on one common strict
subsequence; no ratio comparison between different groups is needed. -/
theorem physical_spanning_singular_cross_scores {m n q f : Nat} (a : Fin q→Nat)
    (W : Nat→Fin n→Fin (n+3)→R) (W0 : Fin n→Fin (n+3)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+3)→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (s : Nat→R) (K H Q S G : R)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : (i : Fin q)→Fin (a i+1)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (dis : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (v : CentroidBlock m→Fin (n+3)→R) (ω : CentroidBlock m→R)
    (l : (i : Fin q)→Fin (a i+1)→R) (lp : ∀ i j,0<l i j)
    (lm : ∀ i,finSum (l i)=1) (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (az : ∀ i j,ω (A i j)=0)
    (pick : Fin 3→Sigma (fun i : Fin q=>Fin (a i+1)))
    (eind : CoordinateIndependent (fun i=>v (A (pick i).1 (pick i).2)))
    (ai : ∀ i (c : Fin (a i+1)→R),finSum c=0→coordinates (fun j=>v (A i j)) c=(fun _=>0)→∀ j,c j=0)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i))
    (fd : ∀ i j k,A i j≠F k) (fp : ∀ i,0<ω (F i))
    (vf : Fin f→Fin (n+3)→R) (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (vf i j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ τ,StrictSteps τ ∧ ∃ α : Nat→(i : Fin q)→Fin (a i+1)→R,
      (∀ t i j,0≤α t i j) ∧ (∀ t i,finSum (α t i)=1) ∧
      let P : Nat→Fin (q+f)→Fin (n+3)→R := fun t=>Fin.addCases
        (fun i=>coordinates (fun j=>Z (τ t) (A i j)) (α t i)) (fun i=>Z (τ t) (F i))
      ∀ i j,i≠j→RealConverges (fun t=>dot (P t i) (P t j)) 0 := by
  classical
  intro inv wl vl
  let Pr := fun i τ=>Nonempty (OwnMacroZeroOn W Z o good (A i) s K S τ)
  have step i σ (ss : StrictSteps σ) : ∃ τ,StrictSteps τ ∧ Pr i (fun t=>σ (τ t)) := by
    have L (X : Nat→R) (v : R) (h : RealConverges X v) := limit_along_strict_steps X v h σ ss
    obtain ⟨τ,ts,⟨P⟩⟩ := physical_spanning_component_single_zero_macro a (fun t=>W (σ t)) W0 (fun i j=>L _ _ (WL i j))
      (fun t=>Z (σ t)) o good (fun t=>s (σ t)) K H Q S G (physical_frame_sync_strict _ _ _ _ _ K H Q S G frame σ ss)
      A ag dis v ω l lp lm lz az pick eind i (ai i)
      (fun D dg=>L _ _ (wl D dg)) (fun D dg j=>L _ _ (vl D dg j))
    exact ⟨τ,ts,⟨⟨P.rows,P.p,P.loc,P.po,P.h,P.α,P.α0,P.α1,P.e,P.b,P.aerr,P.aerr0,P.aerrL,
      P.e0,P.eL,P.b0,P.bL,P.ext,P.axis,P.budget,P.vanish⟩⟩⟩
  obtain ⟨τ,ts,all⟩ := finite_synchronous_strict_subsequence Pr step
    (fun i σ τ ts H=>by obtain ⟨h⟩:=H;exact own_macro_zero_further W Z o good (A i) s K S σ τ ts h)
  let B (i : Fin q) := Classical.choice (all i)
  let U := fun t i=>coordinates (fun j=>Z (τ t) (A i j)) ((B i).α t)
  let M := fun t i=>orthogonalResidual (fun j=>W (τ t) ((B i).p j)) ((B i).h t) (U t i)
  let Y := fun t i=>Z (τ t) (F i)
  let P : Nat→Fin (q+f)→Fin (n+3)→R := fun t=>Fin.addCases (U t) (Y t)
  have s0 := frame.2.1
  have FY i : vf i=(fun _=>0) :=
    physical_finite_receiver_in_spanning_singular_family a W W0 WL Z o good s K H Q S G frame
      A ag v ω l lp lz az pick eind (F i) (fg i) (fun j k=>fd j k i) (fp i) (vf i) (fL i) wl vl
  have YL i j : RealConverges (fun t=>Y t i j) 0 := by
    have H := limit_along_strict_steps _ _ (fL i j) τ ts
    rwa [FY] at H
  have UL i j (ne : i≠j) : RealConverges (fun t=>dot (U t i) (U t j)) 0 := by
    let h := B j
    let Wj := fun t r=>W (τ t) (h.p r)
    let cj := fun t=>projectionCoefficients (Wj t) (h.h t) (U t j)
    have AX t r :
        realAbs (dot (M t i) (Wj t r))≤(s (τ t)*(B i).e t)*
          (K-dot (U t i) (Z (τ t) (A j (h.loc r)))) := by
      have X := (B i).axis t (h.p r) (fun k=>by rw [h.po];exact dis j i (Ne.symm ne) _ _)
      rw [h.po] at X
      simpa only [dot_comm (M t i)] using X
    have rel := two_owner_external_cross_tail (fun t=>U t i) (fun t=>M t i) (fun t k=>Z (τ t) (A j k))
      h.α h.α0 h.α1 Wj cj h.loc K S (B i).aerr (fun t=>s (τ t)) (B i).e h.b
      (B i).aerr0 (fun t=>s0 _) (B i).e0 h.b0 (B i).aerrL (B i).eL h.bL
      (fun t k=>((B i).ext t _ (ag j k) (fun v=>dis j i (Ne.symm ne) k v)).1)
      (fun t k=>((B i).ext t _ (ag j k) (fun v=>dis j i (Ne.symm ne) k v)).2)
      AX h.budget
    have E : RelativeScoreTail (fun t=>dot (U t i) (U t j)) (fun t=>dot (M t i) (M t j)) K := rel
    have L := limit_dot _ _ _ _ (B i).vanish (B j).vanish
    rw [AwgnFieldProjection.dot_zero_right] at L
    exact relative_score_tail_limit E L
  have UYL i j : RealConverges (fun t=>dot (U t i) (Y t j)) 0 := by
    have E (t : Nat) := (B i).ext t (F j) (fg j) (fun k=>Ne.symm (fd i k j))
    have rel : RelativeScoreTail (fun t=>dot (U t i) (Y t j)) (fun t=>dot (M t i) (Y t j)) K :=
      ⟨fun t=>(E t).1,(B i).aerr,fun _=>0,(B i).aerr0,fun _=>AwgnFieldToolkit.le_refl,(B i).aerrL,
        limit_const 0,fun t=>by rw [AwgnFieldToolkit.add_zero];exact (E t).2⟩
    have L := limit_dot _ _ _ _ (B i).vanish (YL j)
    rw [AwgnFieldProjection.dot_zero_right] at L
    exact relative_score_tail_limit rel L
  have YUL i j : RealConverges (fun t=>dot (Y t i) (U t j)) 0 := by
    have E : (fun t=>dot (Y t i) (U t j))=(fun t=>dot (U t j) (Y t i)) := funext (fun _=>dot_comm ..)
    rw [E]
    exact UYL j i
  have YYL i j : RealConverges (fun t=>dot (Y t i) (Y t j)) 0 := by
    have L := limit_dot _ _ _ _ (YL i) (YL j)
    rwa [AwgnFieldProjection.dot_zero_right] at L
  refine ⟨τ,ts,fun t i=>(B i).α t,fun t i=>(B i).α0 t,fun t i=>(B i).α1 t,?_⟩
  change ∀ i j,i≠j→RealConverges (fun t=>dot (P t i) (P t j)) 0
  intro i j
  refine Fin.addCases (m:=q) (n:=f) (fun u=>?_ ) (fun u=>?_ ) i
  · refine Fin.addCases (m:=q) (n:=f) (fun v h=>?_ ) (fun v _=>?_ ) j
    · simpa only [P,Fin.addCases_left] using UL u v (fun e=>h (congrArg (Fin.castAdd f) e))
    · simpa only [P,Fin.addCases_left,Fin.addCases_right] using UYL u v
  · refine Fin.addCases (m:=q) (n:=f) (fun v _=>?_ ) (fun v _=>?_ ) j
    · simpa only [P,Fin.addCases_left,Fin.addCases_right] using YUL u v
    · simpa only [P,Fin.addCases_right] using YYL u v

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
