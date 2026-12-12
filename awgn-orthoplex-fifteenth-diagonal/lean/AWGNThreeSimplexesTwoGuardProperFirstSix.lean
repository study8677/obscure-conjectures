import AWGNRetainedSimplexClosedByOldDiverger
import AWGNCenteredSimplexRatesRebase
import AWGNNegativeLineSingleDivergentIndex
import AWGNSecondUnionFrame
import AWGNActivatedSimplexHeadRetunesLastGuard
import AWGNSimplexWithGuardFamilyNegativeLineFirstSix
import AWGNThreeGuardSeparatedFace
import AWGNThreeGuardComplementRay
import AWGNDependentFamilyThreeGuardFullPolarRoutesSix
import AWGNFullTailAnyGuardFullSupportSix
import AWGNSimplexFamilyCompactPolarGeometryFiveSixResidual
import AWGNBoundedAnyFamilyFullPolarCone
import AWGNFullPolarDisjointActiveSupports

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 14000000 in
theorem three_simplexes_two_guard_proper_first_six {m n f : Nat} (a : Fin 3→Nat)
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : (i : Fin 3)→Fin (a i+1)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (aa : ∀ i j,i≠j→∀ a b,A i a≠A j b)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j a,F i≠A j a)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+6)→R)
    (az : ∀ i j,ω (A i j)=0)
    (l : (i : Fin 3)→Fin (a i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (D : Fin 3→CentroidBlock m) (dg : ∀ i,good (D i)) (dz : ∀ i,ω (D i)=0)
    (da : ∀ i j a,D i≠A j a) (df : ∀ i j,D i≠F j)
    (pick : Fin 3→Sigma (fun i : Fin 3=>Fin (a i+1)))
    (EI : CoordinateIndependent (fun i=>v (A (pick i).1 (pick i).2))) (DI : CoordinateIndependent (fun i=>v (D i)))
    (ED : ∀ i a j,dot (v (A i a)) (v (D j))=0)
    (pk : ∀ i,SimplexCompactCovering W W0 Z o good (A i) s K S v id)
    (ai : ∀ i,Function.Injective (A i)) (di : Function.Injective D)
    (ta : ∀ i,CoordinateIndependent (fun j : Fin (a i)=>v (A i j.succ)))
    (ready : ∀ i,(pk i).weight=0→Nonempty (CenteredSimplexPhysicalRates W W0 Z o good
      (A i) s K H Q S G fr v (pk i)))
    (i : Fin 3) (wz : (pk i).weight=0)
    (u v' e : Fin 3) (uv : u≠v') (c : Fin 3→R) (c0 : ∀ j,0≤c j)
    (cup : 0<c u) (cvp : 0<c v') (cez : c e=0)
    (ce : (pk i).val=(fun j=> -(coordinates (fun j=>v (D j)) c j)))
    (part : ∀ x z,c x=0→0<c z→dot (v (D x)) (v (D z))=0)
    (pcoef : Fin (3+f)→Fin 3→R) (p0 : ∀ j k,0≤pcoef j k)
    (mp : ∀ a,0<c a→∀ j,i≠j→dot (v (D a)) (pk j).val=0)
    (y : Fin f→Fin (n+6)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (fp : ∀ a,0<c a→∀ j,dot (v (D a)) (y j)=0)
    (pex : ∀ j,(Fin.addCases (fun i=>(pk i).val) y : Fin (3+f)→Fin (n+6)→R) j =
        (fun l=> -(coordinates (fun i=>v (D i)) (pcoef j) l))) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    let ix := omitFamilyIndex i
    let Da := fun j=>D (twoGuardFace u v' j)
    let Gd := D e
    let A₀ := A i
    let C : Fin ((a i+1)+2)→CentroidBlock m := Fin.addCases A₀ Da
    let ref := joinVectors (fun j : Fin (a i)=>v (A₀ j.succ)) (fun j=>v (Da j))
    Nonempty (ThreeGroupTargetWitness good Z F) ∨
    ((∃ τ : Nat→Nat,StrictSteps τ ∧ ∃ θ : Nat→Fin ((a i+1)+3)→R,
      (∀ t j,0≤θ t j) ∧ (∀ t,finSum (θ t)=1) ∧
      HasTargetDotEdges ((2+f)+1) (fun t=>Fin.cases
        (coordinates (fun j=>Z (τ t) (Fin.addCases (m:=a i+1) (n:=3) A₀ (fun j=>D (Fin.addCases (twoGuardFace u v') (fun _ : Fin 1=>e) j)) j)) (θ t))
        (Fin.addCases (fun j=>coordinates (fun k=>Z (τ t) (A (ix j) k)) ((pk (ix j)).α (τ t))) (fun j=>Z (τ t) (F j)))))) ∨
    (∃ act : ActivatedSimplexGuards W Z o good s K H Q S G fr C ref,
      ∃ Rn : Nat,∃ p : Fin Rn→Fin n,∃ hp : ∀ t,CoordinateIndependent (fun i=>W t (p i)),
      ∃ ρ : Fin Rn→Fin ((a i+1)+2),(∀ i,o (p i)=C (ρ i)) ∧
      (∀ j,(∃ i,o j=C i)→∃ i,p i=j) ∧
      ∃ σ : Nat→Nat,StrictSteps σ ∧
      let τ := fun t=>act.σ (σ t)
      let U := fun t=>coordinates (fun i=>Z (τ t) (C i)) (act.θ (σ t))
      let P := fun t=>orthogonalResidual (fun i=>W (τ t) (p i)) (hp (τ t)) (U t)
      let V := fun t i=>coordinates (fun j=>Z (τ t) (A (ix i) j)) ((pk (ix i)).α (τ t))
      ∃ h c : R,0≤h ∧ c≤0 ∧ h+coordSize (fun j=>c*v Gd j)=1 ∧
      RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0) h ∧
      (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0*P t j) (c*v Gd j)) ∧
      HasTargetDotEdges ((2+f)+1) (fun t=>Fin.cases (U t) (Fin.addCases (V t) (fun i=>Z (τ t) (F i)))) ∧
      (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0*
        orthogonalResidual (W (τ t)) (fr.2.2.2.2.2.2.2.1 (τ t)) (U t) j) (c*v Gd j)) ∧
      (h=0→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0*
        inv (τ t) Gd*(K-dot (U t) (Z (τ t) Gd))) (-(dot (fun j=>c*v Gd j) (v Gd))))) := by
  classical
  intro inv iw iv ix Da Gd A₀ C ref
  have ue : u≠e := by intro h;subst e;rw [cez] at cup;grind only
  have ve : v'≠e := by intro h;subst e;rw [cez] at cvp;grind only
  have avoid j : ix j≠i := omitFamilyIndex_not i j
  have ixI : Function.Injective ix := omitFamilyIndex_inj i
  let pick₂ := twoGuardFace u v'
  have pi : Function.Injective pick₂ := two_guard_face_injective uv
  have escape j : pick₂ j≠e := Fin.cases (motive:=fun j=>pick₂ j≠e) ue (fun _=>ve) j
  have pos j : 0<c (pick₂ j) := two_guard_face_positive cup cvp j
  let Gv := fun j=>v (D j)
  have pr (x : Fin (n+6)→R) (b : Fin 3→R) (ex : x=(fun l=> -(coordinates Gv b l)))
      (pe : ∀ j,0<c j→dot (Gv j) x=0) : x=(fun l=>(-b e)*Gv e l) := by
    have Z j (ne : j≠e) : b j=0 := by
      rcases two_guard_face_covers uv ue ve j with h|⟨r,hr⟩
      · exact (ne h).elim
      · have jp : 0<c j := by rw [←hr];exact pos r
        apply orthogonal_polar_vectors_disjoint_supports Gv DI c b c0 part _ j jp
        intro j hi
        have eq := pe j hi
        rw [ex,show (fun l=> -(coordinates Gv b l))=(fun l=>(-1:R)*coordinates Gv b l) by funext l;grind only,
          dot_scale_right_real] at eq
        grind only
    rw [ex,three_guard_singleton_coordinates Gv b e Z]
    funext j
    grind only
  have bzero j : (pk (ix j)).val = (fun l=> -pcoef (Fin.castAdd f (ix j)) e*v Gd l) :=
    pr _ _ (by simpa only [Fin.addCases_left] using pex (Fin.castAdd f (ix j))) (fun a pa=>mp a pa _ (Ne.symm (avoid j)))
  have fzero j : y j=(fun l=> -pcoef (Fin.natAdd 3 j) e*v Gd l) :=
    pr _ _ (by simpa only [Fin.addCases_right] using pex (Fin.natAdd 3 j)) (fun a pa=>fp a pa j)
  have dp : 0<dot (v Gd) (v Gd) := by
    have h := AwgnFieldProjection.dot_self_nonneg (v Gd)
    apply Classical.byContradiction
    intro ne
    have h' : dot (v Gd) (v Gd)=0 := by grind only
    let p : Fin 3→R := fun j=>if j=e then 1 else 0
    have eK l : finSum (fun j=>p j*v (D j) l)=0 := by
      have et : (fun j=>p j*v (D j) l)=(fun j=>if j=e then v Gd l else 0) := by
        funext j;by_cases h:j=e
        · subst j;simp only [p,ite_true,Lean.Grind.Semiring.one_mul,Gd]
        · simp only [p,h,ite_false,AwgnFieldToolkit.zero_mul]
      rw [et,AwgnFieldProjection.finSum_single]
      exact AwgnFieldProjection.dot_self_eq_zero _ h' l
    have k := DI p eK e
    simp only [p,ite_true] at k
    grind only
  have dzero : (pk i).val=(fun j=> -(coordinates (fun a=>v (Da a)) (fun a=>c (pick₂ a)) j)) := by
    rw [ce,two_guard_face_coordinates Gv c uv ue ve cez]
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have norm D (gd : good D) j : dot (W0 j) (v D)=0 := geom.2.1 _ gd _ _ (fun t=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (iv D gd) j
  have span (x : Fin (n+6)→R) (xw : ∀ j,dot (W0 j) x=0) (xa : ∀ (j : Fin (a i)),dot (v (A₀ j.succ)) x=0)
      (xd : ∀ j,dot (v (Da j)) x=0) (xb : ∀ j k,dot (v (A (ix j) k)) x=0)
      (xp : dot (v Gd) x≤0) : ∃ c:R,c≤0 ∧ x=(fun j=>c*v Gd j) := by
    apply full_span_with_one_guard_polar_ray (fun j=>a (ix j)) W0 (joinVectors (fun j : Fin (a i)=>v (A₀ j.succ)) (fun j=>v (Da j)))
      (fun j k=>v (A (ix j) k)) (v Gd) dp (norm Gd (dg e)) ?_ (fun j k=>ED (ix j) k e) ?_ x xw ?_ xb xp
    · intro j
      exact Fin.addCases (motive:=fun j=>dot (joinVectors (fun j : Fin (a i)=>v (A₀ j.succ)) (fun j=>v (Da j)) j) (v Gd)=0)
        (fun j=>by simpa only [joinVectors,Fin.addCases_left] using ED i j.succ e)
        (fun j=>by simpa only [joinVectors,Fin.addCases_right,dot_comm (v (Da j)),Da,Gd] using part e (pick₂ j) cez (pos j)) j
    · intro z zw ze zb zg
      apply any_orthogonal_three_family_full_span_six (e:=3) (b:=3) (by decide)
        W0 (fun j=>v (A (pick j).1 (pick j).2)) Gv geom.1 EI DI
        (fun j k=>norm _ (ag _ _) j) (fun j k=>norm _ (dg _) j) (fun j k=>ED _ _ k) z zw ?_ ?_
      · intro k
        change dot (v (A (pick k).1 (pick k).2)) z=0
        rcases omitFamilyIndex_covers i (pick k).1 with h|⟨j,h⟩
        · generalize (pick k).2=j
          revert j
          rw [h]
          intro j
          have tail (t : Fin (a i)) : dot (v (A i t.succ)) z=0 := by
            have k := ze (Fin.castAdd 2 t)
            simpa only [joinVectors,Fin.addCases_left] using k
          refine Fin.cases ?_ tail j
          have L := congrArg (dot z) (lz i)
          rw [AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.dot_zero_right,AwgnFieldProjection.finSum_succ] at L
          have eq : (fun j : Fin (a i)=>l i j.succ*dot z (v (A i j.succ)))=(fun _=>0) := by
            funext j;rw [dot_comm z,tail,AwgnFieldToolkit.mul_zero]
          rw [eq,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] at L
          have inv := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show l i 0≠0 by have p:=lp i 0;grind only)
          have E := congrArg (fun b:R=>b*(1/l i 0)) L
          rw [dot_comm]
          grind only
        · generalize (pick k).2=r
          revert r
          rw [h]
          exact zb j
      · intro j
        rcases two_guard_face_covers uv ue ve j with h|⟨u,h⟩
        · rw [h];exact zg
        · rw [←h]
          have k := ze (Fin.natAdd (a i) u)
          simpa only [joinVectors,Fin.addCases_right,Da] using k
    · intro j
      exact Fin.addCases (motive:=fun j=>dot (joinVectors (fun j : Fin (a i)=>v (A₀ j.succ)) (fun j=>v (Da j)) j) x=0)
        (fun j=>by simpa only [joinVectors,Fin.addCases_left] using xa j)
        (fun j=>by simpa only [joinVectors,Fin.addCases_right] using xd j) j
  obtain ⟨r0⟩ := ready i wz
  have initial := divergent_centered_simplex_with_guard_family_negative_line_first_six (fun j=>a (ix j)) W W0 WL Z o good s K H Q S G K0 sp fr
    A₀ Da (ag i) (fun j=>dg (pick₂ j)) (ai i) (fun _ _ h=>pi (di h)) (fun j k=>da (pick₂ j) i k)
    (fun j=>A (ix j)) (fun j=>ag (ix j)) (fun j k=>aa _ _ (avoid j) k) (fun j k a=>Ne.symm (da (pick₂ a) (ix j) k))
    (fun j k ne=>aa _ _ (fun e=>ne (ixI e))) v ω (fun j=>dz (pick₂ j)) (fun j=>az (ix j)) (pk i) r0
    (fun j=>pk (ix j)) F fg (fun j=>fa j i) (fun j k=>Ne.symm (df (pick₂ k) j)) (fun j k=>fa j (ix k)) fi
    Gd (dg e) (dz e) (da e i) (fun j h=>escape j (di h.symm)) dp (fun j=> -pcoef (Fin.natAdd 3 j) e)
    (fun j=>by have q:=p0 (Fin.natAdd 3 j) e;grind only) (fun i j=>by simpa only [fzero] using yL i j)
    (fun j=>l (ix j)) (fun j=>lp (ix j)) (fun j=>lz (ix j)) wz (fun j=> -pcoef (Fin.castAdd f (ix j)) e)
    (fun j=>by have q:=p0 (Fin.castAdd f (ix j)) e;grind only) bzero (fun j=>c (pick₂ j)) pos dzero
    (ta i) (independent_injective_owner_subframe _ DI pick₂ (fun _ _ h=>pi h)) (fun j k=>ED i j.succ (pick₂ k))
    span iw iv

  obtain ⟨act,nn,rows,hp,loc,po,co,σ,ss,h,r,h0,r0,mc,hL,xL,terminal,glob,defL⟩ := initial
  by_cases head : h=0
  · rcases terminal with ed|⟨j,jz,jn,other⟩
    · exact Or.inr (Or.inr ⟨act,nn,rows,hp,loc,po,co,σ,ss,h,r,h0,r0,mc,hL,xL,ed,glob,defL⟩)
    · have j0 : j=0 := by
        apply Classical.byContradiction
        intro ne
        have H := (other 0 (Ne.symm ne)).1
        change 0<h at H
        rw [head] at H
        grind only
      subst j
      change r<0 at jn
      let τ := fun t=>act.σ (σ t)
      let U := fun t=>coordinates (fun j=>Z (τ t) (C j)) (act.θ (σ t))
      let P := fun t=>orthogonalResidual (fun j=>W (τ t) (rows j)) (hp (τ t)) (U t)
      let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
      have ts : StrictSteps τ := strict_steps_compose_sequences act.σ σ act.ss ss
      have refI : CoordinateIndependent ref :=
        AwgnFieldProjection.independent_orthogonal_join _ _ (ta i)
          (independent_injective_owner_subframe _ DI pick₂ (fun _ _ h=>pi h)) (fun j k=>ED i j.succ (pick₂ k))
      have refW j k : dot (W0 j) (ref k)=0 := Fin.addCases (motive:=fun k=>dot (W0 j) (ref k)=0)
        (fun k=>by simpa only [ref,joinVectors,Fin.addCases_left] using norm _ (ag i k.succ) j)
        (fun k=>by simpa only [ref,joinVectors,Fin.addCases_right] using norm _ (dg (pick₂ k)) j) k
      have refD j : dot (ref j) (v Gd)=0 := Fin.addCases (motive:=fun j=>dot (ref j) (v Gd)=0)
        (fun j=>by simpa only [ref,joinVectors,Fin.addCases_left] using ED i j.succ e)
        (fun j=>by simpa only [ref,joinVectors,Fin.addCases_right,dot_comm (v (Da j)),Da,Gd] using part e (pick₂ j) cez (pos j)) j
      have agC j : good (C j) := Fin.addCases (motive:=fun j=>good (C j))
        (fun j=>by simpa only [C,Fin.addCases_left] using ag i j)
        (fun j=>by simpa only [C,Fin.addCases_right] using dg (pick₂ j)) j
      have aiC : Function.Injective C := fin_join_injective_disjoint A₀ Da (ai i)
        (fun _ _ h=>pi (di h)) (fun j k=>Ne.symm (da (pick₂ k) i j))
      have disC Y (aa : ∀ j,Y≠A₀ j) (dd : ∀ j,Y≠Da j) j : Y≠C j := Fin.addCases (motive:=fun j=>Y≠C j)
        (fun j=>by simpa only [C,Fin.addCases_left] using aa j)
        (fun j=>by simpa only [C,Fin.addCases_right] using dd j) j
      have kills (x : Fin (n+6)→R) (xw : ∀ j,dot (W0 j) x=0) (xr : ∀ j,dot (ref j) x=0)
          (xg : dot (v Gd) x=0) (xb : ∀ j k,dot (v (A (ix j) k)) x=0) : x=(fun _=>0) := by
        obtain ⟨c',cn',eq⟩ := span x xw
          (fun j=>by simpa only [ref,joinVectors,Fin.addCases_left] using xr (Fin.castAdd 2 j))
          (fun j=>by simpa only [ref,joinVectors,Fin.addCases_right] using xr (Fin.natAdd (a i) j)) xb
          (by rw [xg];exact AwgnFieldToolkit.le_refl)
        have H := congrArg (dot (v Gd)) eq
        rw [xg,dot_scale_right_real] at H
        have zz : c'=0 := by
          have E := AwgnFieldToolkit.div_mul_cancel (a:=1) (show dot (v Gd) (v Gd)≠0 by grind only)
          have J := congrArg (fun z:R=>z*(1/dot (v Gd) (v Gd))) H
          grind only
        simpa only [zz,AwgnFieldToolkit.zero_mul] using eq
      have eqr : ∀ x : R,-(-r*x)=r*x := fun x=>by grind only
      have bl j l : RealConverges (fun t=>orthogonalResidual (fun k=>W (τ t) ((pk (ix j)).p k))
          ((pk (ix j)).h (τ t)) (coordinates (fun k=>Z (τ t) (A (ix j) k)) ((pk (ix j)).α (τ t))) l) 0 := by
        simpa only [Fin.cases_succ,Fin.addCases_left] using (other ((Fin.castAdd f j).succ) (Fin.succ_ne_zero _)).2.2 l
      have fl j l : RealConverges (fun t=>Z (τ t) (F j) l) 0 := by
        simpa only [Fin.cases_succ,Fin.addCases_right] using (other ((Fin.natAdd 2 j).succ) (Fin.succ_ne_zero _)).2.2 l
      obtain ⟨η,es,θ,θp,θm,ed⟩ := activated_simplex_head_retunes_last_guard_six (fun j=>a (ix j))
        W W0 WL Z o good s K H Q S G sp fr C agC aiC ref refI refW act σ ss q (fun t=>compact_weight_positive _ _)
        v ω Gd (dg e) (disC Gd (da e i) (fun j h=>escape j (di h.symm))) (dz e) dp refD (-r)
        (by grind only) (fun j=>A (ix j)) (fun j=>ag (ix j))
        (fun j k=>disC _ (aa _ _ (avoid j) k) (fun l=>Ne.symm (da (pick₂ l) (ix j) k)))
        (fun j k=>Ne.symm (da e (ix j) k)) (fun j k ne=>aa _ _ (fun e=>ne (ixI e)))
        (fun j=>az (ix j)) (fun j=>l (ix j)) (fun j=>lp (ix j)) (fun j=>lz (ix j))
        (fun j=>pk (ix j)) F fg (fun j=>disC _ (fa j i) (fun l=>Ne.symm (df (pick₂ l) j)))
        (fun j=>Ne.symm (df e j)) (fun j k=>fa j (ix k)) kills
        (fun j=>by simpa only [eqr] using glob j) (by simpa only [eqr] using defL head) iw iv bl fl
      have flat : appendReservedOwner C Gd=
          Fin.addCases (m:=a i+1) (n:=3) A₀ (fun j=>D (Fin.addCases (twoGuardFace u v') (fun _ : Fin 1=>e) j)) :=
        append_reserved_guard_face_flat A₀ D u v' e
      exact Or.inr (Or.inl ⟨(fun t=>τ (η t)),strict_steps_compose_sequences τ η ts es,θ,θp,θm,by simpa only [flat] using ed⟩)
  · rcases terminal with ed|res
    · exact Or.inr (Or.inr ⟨act,nn,rows,hp,loc,po,co,σ,ss,h,r,h0,r0,mc,hL,xL,ed,glob,defL⟩)
    · let τ := fun t=>act.σ (σ t)
      have ts : StrictSteps τ := strict_steps_compose_sequences act.σ σ act.ss ss
      let frτ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
      let Lτ := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>limit_along_strict_steps u c h τ ts
      let Lσ := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>limit_along_strict_steps u c h σ ss
      let U := fun t=>coordinates (fun j=>Z (τ t) (C j)) (act.θ (σ t))
      let P := fun t=>orthogonalResidual (fun j=>W (τ t) (rows j)) (hp (τ t)) (U t)
      let V := fun t j=>coordinates (fun l=>Z (τ t) (A (ix j) l)) ((pk (ix j)).α (τ t))
      let Rf := fun t j=>orthogonalResidual (fun l=>W (τ t) ((pk (ix j)).p l)) ((pk (ix j)).h (τ t)) (V t j)
      let All : Nat→Fin ((2+f)+1)→Fin (n+6)→R := fun t=>Fin.cases (P t) (Fin.addCases (Rf t) (fun j=>Z (τ t) (F j)))
      have ch := one_sided_line_divergent_index_routes h r (fun j=>(pk (ix j)).weight)
        (fun j=> -pcoef (Fin.castAdd f (ix j)) e) (fun j=> -pcoef (Fin.natAdd 3 j) e)
        (Q:=fun j=>∀ a,RealConverges (fun t=>All t j a) 0) (H:=res)
      rcases ch with ⟨z,_⟩|⟨j,jz,jn,ph,r0',p0',other,ff⟩
      · exact (head z).elim
      · let j' := other_polar_label j
        have jne : j'≠j := other_polar_label_ne j
        let active := ix j
        let rest := ix j'
        have act_ne : active≠i := avoid j
        have rest_ne : rest≠i := avoid j'
        have ra_ne : rest≠active := fun eq=>jne (ixI eq)
        let aCore : Fin 2→Nat := Fin.cases (a i) (fun _ : Fin 1=>a rest)
        let Gcore : (g : Fin 2)→Fin (aCore g+1)→CentroidBlock m :=
          Fin.cases (motive:=fun g=>Fin (aCore g+1)→CentroidBlock m) (A i) (fun _=>A rest)
        let lcore : (g : Fin 2)→Fin (aCore g+1)→R :=
          Fin.cases (motive:=fun g=>Fin (aCore g+1)→R) (l i) (fun _=>l rest)
        have agC j : good (C j) := Fin.addCases (motive:=fun j=>good (C j))
          (fun j=>by simpa only [C,Fin.addCases_left] using ag i j)
          (fun j=>by simpa only [C,Fin.addCases_right] using dg (pick₂ j)) j
        have aiC : Function.Injective C := fin_join_injective_disjoint A₀ Da (ai i)
          (fun _ _ h=>pi (di h)) (fun j k=>Ne.symm (da (pick₂ k) i j))
        have disC Y (aa : ∀ j,Y≠A₀ j) (dd : ∀ j,Y≠Da j) j : Y≠C j := Fin.addCases (motive:=fun j=>Y≠C j)
          (fun j=>by simpa only [C,Fin.addCases_left] using aa j)
          (fun j=>by simpa only [C,Fin.addCases_right] using dd j) j
        obtain ⟨RB⟩ := ready active jz
        let cb := pcoef (Fin.castAdd f active) e
        have cbp : 0<cb := by dsimp [cb];change -pcoef (Fin.castAdd f active) e<0 at jn;grind only
        have bv : (pk active).val=(fun l=> -(cb*v Gd l)) := by
          rw [bzero j]
          funext k
          change -pcoef (Fin.castAdd f active) e*v Gd k= -(cb*v Gd k)
          dsimp [cb]
          grind only
        have cb0 l : RealConverges (fun t=>Rf t j' l) 0 := by
          simpa only [All,Fin.cases_succ,Fin.addCases_left] using (other j' jne).2.2 l
        have cf0 i l : RealConverges (fun t=>Z (τ t) (F i) l) 0 := by
          simpa only [All,Fin.cases_succ,Fin.addCases_right] using (ff i).2 l
        have spanReturned (x : Fin (n+6)→R) (xW : ∀ i,dot (W0 i) x=0)
            (xB : ∀ j : Fin (a active),dot (v (A active j.succ)) x=0) (xD : dot (v Gd) x=0)
            (xCore : ∀ j k,dot (v (Gcore j k)) x=0) (xGS : ∀ j,dot (v (Da j)) x=0) :
            x=(fun _=>0) := by
          apply any_orthogonal_three_family_full_span_six (e:=3) (b:=3) (by decide)
            W0 (fun j=>v (A (pick j).1 (pick j).2)) Gv geom.1 EI DI
            (fun j k=>norm _ (ag _ _) j) (fun j k=>norm _ (dg _) j) (fun _ _=>ED _ _ _) x xW ?_ ?_
          · intro z
            have locpol (group : Fin 3) : ∀ k,dot (v (A group k)) x=0 := by
              rcases three_distinct_fin_three_cover i active rest group (Ne.symm act_ne) rest_ne ra_ne
                with e|e|e
              · subst group;exact xCore 0
              · subst group
                intro j
                refine Fin.cases ?_ xB j
                have L := congrArg (dot x) (lz active)
                rw [AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.dot_zero_right,AwgnFieldProjection.finSum_succ] at L
                have eq : (fun j : Fin (a active)=>l active j.succ*dot x (v (A active j.succ)))=(fun _=>0) := by
                  funext j;rw [dot_comm x,xB,AwgnFieldToolkit.mul_zero]
                rw [eq,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] at L
                have inv := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show l active 0≠0 by have p:=lp active 0;grind only)
                have E := congrArg (fun b:R=>b*(1/l active 0)) L
                rw [dot_comm]
                grind only
              · subst group;exact xCore 1
            exact locpol (pick z).1 (pick z).2
          · intro j
            rcases two_guard_face_covers uv ue ve j with h|⟨u,h⟩
            · rw [h];exact xD
            · rw [←h];exact xGS u
        have cons := retained_simplex_consumes_last_guard_closed_six aCore
          (fun t=>W (τ t)) W0 (fun i j=>Lτ _ _ (WL i j)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K H Q S G K0
          (fun t=>sp (τ t)) frτ C agC aiC (fun t=>act.θ (σ t)) (fun t=>act.tp (σ t)) (fun t=>act.tm (σ t))
          (fun i j=>Lσ _ _ (act.rate i j)) rows loc
          (independent_pullback_indices_injective (W (τ 0)) rows (hp (τ 0))) po (fun t=>hp (τ t))
          p0' (A active) (ag active) (ai active)
          (fun j=>disC _ (aa _ _ act_ne j) (fun k=>Ne.symm (da (pick₂ k) active j)))
          Gd (dg e) (da e active) (disC Gd (da e i) (fun j h=>escape j (di h.symm)))
          v ω (dz e) dp (fun j=>ED active j.succ e) (ta active)
          ((pk active).rebase τ ts) jz (RB.along τ ts) cb cbp bv
          (A rest) (ag rest) (fun j=>disC _ (aa _ _ rest_ne j) (fun k=>Ne.symm (da (pick₂ k) rest j)))
          (aa _ _ ra_ne) (fun j=>Ne.symm (da e rest j)) ((pk rest).rebase τ ts) cb0
          F fg fi (fun j=>disC _ (fa j i) (fun k=>Ne.symm (df (pick₂ k) j))) (fun j=>fa j active)
          (fun j=>Ne.symm (df e j)) (fun j=>fa j rest) cf0
          Gcore (fun j=>Fin.cases (motive:=fun g=>∀ i,good (Gcore g i)) (ag i) (fun _=>ag rest) j)
          (fun j=>Fin.cases (motive:=fun g=>∀ j u,Gcore g j≠A active u) (aa _ _ (Ne.symm act_ne)) (fun _=>aa _ _ ra_ne) j)
          (fun j=>Fin.cases (motive:=fun g=>∀ j,Gcore g j≠Gd) (fun j=>Ne.symm (da e i j)) (fun _ j=>Ne.symm (da e rest j)) j)
          (fun j=>Fin.cases (motive:=fun g=>∀ j,ω (Gcore g j)=0) (az i) (fun _=>az rest) j)
          lcore (fun j=>Fin.cases (motive:=fun g=>∀ j,0<lcore g j) (lp i) (fun _=>lp rest) j)
          (fun j=>Fin.cases (motive:=fun g=>coordinates (fun j=>v (Gcore g j)) (lcore g)=(fun _=>0)) (lz i) (fun _=>lz rest) j)
          Da (fun j=>dg (pick₂ j)) (fun j=>dz (pick₂ j)) (fun j=>da (pick₂ j) active)
          (fun j h=>escape j (di h))
          (A i) (ag i) (aa _ _ (Ne.symm act_ne)) (fun j=>Ne.symm (da e i j))
          ((pk i).rebase τ ts) wz (fun j=>c (pick₂ j)) pos dzero spanReturned
          (fun D m=>Lτ _ _ (iw D m)) (fun D m j=>Lτ _ _ (iv D m j))
        obtain ⟨p⟩ := cons
        exact Or.inl ⟨⟨(fun t=>τ (p.σ t)),strict_steps_compose_sequences τ p.σ ts p.ss,
          p.arity,p.A,p.ag,p.aa,p.af,p.α,p.ap,p.am,p.edges⟩⟩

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
