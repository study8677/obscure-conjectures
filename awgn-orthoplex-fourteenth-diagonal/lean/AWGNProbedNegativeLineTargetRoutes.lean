import AWGNProbedMergeCompactNegativeLine
import AWGNOneSidedMacroLine

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem probed_merge_bounded_or_divergent_negative_line {m n r a e b f : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : ∀ i j,A i=A j→i=j)
    (p : Fin r→Fin n) (ρ : Fin r→Fin a) (pi : ∀ i j,p i=p j→i=j)
    (po : ∀ i,o (p i)=A (ρ i)) (co : ∀ i,(∃ j,o i=A j)→∃ q,p q=i)
    (hp : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (γ : Nat→Fin a→R) (γp : ∀ t i,0<γ t i) (γm : ∀ t,finSum (γ t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*γ t j/γ t i) 0)
    (E : Fin e→Fin (n+4)→R) (B : Fin (b+1)→CentroidBlock m)
    (bg : ∀ i,good (B i)) (bd : ∀ i a,B i≠A a)
    (v : CentroidBlock m→Fin (n+4)→R) (ω : CentroidBlock m→R)
    (bz : ∀ i,ω (B i)=0)
    (l : Fin (b+1)→R) (lp : ∀ j,0<l j)
    (lz : coordinates (fun j=>v (B j)) l=(fun _=>0))
    (Gd : CentroidBlock m) (gg : good Gd) (gd : ∀ i,Gd≠A i) (gz : ω Gd=0)
    (span : ∀ x : Fin (n+4)→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
       (∀ j,dot (v (B j)) x=0)→dot (v Gd) x≤0→∃ c:R,c≤0 ∧ x=(fun j=>c*v Gd j))
    (pc : SimplexCompactCovering W W0 Z o good B s K S v id)
    (pcp : 0<pc.weight)
    (bv : R) (bv0 : bv≤0) (bvE : pc.val=(fun j=>bv*v Gd j))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fa : ∀ i j,F i≠A j)
    (fb : ∀ i j,F i≠B j) (fi : Function.Injective F)
    (coefF : Fin f→R) (fn : ∀ i,coefF i≤0)
    (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (coefF i*v Gd j))
    (dp : 0<dot (v Gd) (v Gd)) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (γ t)
    let P := fun t=>orthogonalResidual (fun i=>W t (p i)) (hp t) (U t)
    let V := fun t=>coordinates (fun i=>Z t (B i)) (pc.α t)
    let Qr := fun t=>orthogonalResidual (fun i=>W t (pc.p i)) (pc.h t) (V t)
    let hw := frame.2.2.2.2.2.2.2.1
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ t i,dot (E i) (orthogonalResidual (W t) (hw t) (U t))=0) →
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ((HasTargetDotEdges (f+2) (fun t (j : Fin (f+2))=>Fin.cases (U (σ t)) (Fin.cases (V (σ t)) (fun i=>Z (σ t) (F i))) j)) ∨
      ∃ c : R,c<0 ∧
        RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0) 0 ∧
        (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0*P (σ t) j) (c*v Gd j)) ∧
        (∀ j,RealConverges (fun t=>Qr (σ t) j) 0) ∧
        (∀ i j,RealConverges (fun t=>Z (σ t) (F i) j) 0) ∧
        ∃ a b M : Nat→R,(∀ t,0≤a t) ∧ (∀ t,0≤b t) ∧ (∀ t,0≤M t) ∧
          RealConverges a 0 ∧ RealConverges (fun t=>b t/s (σ t)) S ∧ RealConverges M 0 ∧
          (∀ t D,good D→(∀ i,D≠A i)→dot (U (σ t)) (Z (σ t) D)≤K ∧
            realAbs (dot (U (σ t)) (Z (σ t) D)-dot (P (σ t)) (Z (σ t) D))≤a t*(K-dot (U (σ t)) (Z (σ t) D))) ∧
          (∀ t i,(∀ j,o i≠A j)→realAbs (dot (W (σ t) i) (P (σ t)))≤b t*(K-dot (U (σ t)) (Z (σ t) (o i)))) ∧
          (∀ t i,s (σ t)*realAbs (projectionCoefficients (fun k=>W (σ t) (p k)) (hp (σ t)) (U (σ t)) i)
            ≤M t*γ (σ t) (ρ i))) := by
  intro U P V Qr hw inv probe invL vl
  obtain ⟨σ,ss,h,c,h0,cn,mass,hL,xL,e,b,M,M0,ML,e0,b0,eL,bL,err,axis,coef⟩ :=
    positive_dependency_probed_merge_compact_negative_line W W0 WL Z o good s K H Q S G sp frame
      A ag ai p ρ pi po co hp γ γp γm rate E B bg bd v ω bz l lp lz Gd gg gd gz span probe invL vl
  let L := fun (a : Nat→R) (d : R) (D : RealConverges a d)=>limit_along_strict_steps a d D σ ss
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0
  let z := fun t=>compactSiteWeight (fun _ : Fin 1=>Qr (σ t)) 0
  have eB t : s (σ t)*(b t/s (σ t))=b t := by
    have h := AwgnFieldToolkit.div_mul_cancel (a:=b t) (show s (σ t)≠0 by have X:=sp (σ t);grind only)
    grind only
  have cross : RelativeScoreTail (fun t=>dot (U (σ t)) (V (σ t))) (fun t=>dot (P (σ t)) (Qr (σ t))) K := by
    let Y := fun t i=>Z (σ t) (B i)
    let T := fun t i=>W (σ t) (pc.p i)
    let coeff := fun t=>projectionCoefficients (T t) (pc.h (σ t)) (V (σ t))
    apply two_owner_external_cross_tail (fun t=>U (σ t)) (fun t=>P (σ t)) Y (fun t=>pc.α (σ t))
      (fun t i=>le_of_lt (pc.ap _ i)) (fun t=>pc.am _) T coeff pc.loc K S e (fun t=>s (σ t))
      (fun t=>b t/s (σ t)) (fun t=>pc.coef (σ t)) e0 (fun t=>le_of_lt (sp _))
      (fun t=>frame_div_nonnegative _ _ (b0 _) (sp _)) (fun t=>pc.coef0 _) eL bL (L _ _ pc.coefL)
      (fun t i=>(err t _ (bg i) (bd i)).1) (fun t i=>(err t _ (bg i) (bd i)).2) ?_ (fun t i=>pc.budget (σ t) i)
    intro t i
    rw [eB,dot_comm (P (σ t))]
    have H := axis t (pc.p i) (fun j=>by rw [pc.po];exact bd _ j)
    rwa [pc.po] at H
  have uF i : RelativeScoreTail (fun t=>dot (U (σ t)) (Z (σ t) (F i))) (fun t=>dot (P (σ t)) (Z (σ t) (F i))) K :=
    ⟨fun t=>(err t _ (fg i) (fa i)).1,e,fun _=>0,e0,fun _=>AwgnFieldToolkit.le_refl,eL,limit_const 0,
      fun t=>by rw [AwgnFieldToolkit.add_zero];exact (err t _ (fg i) (fa i)).2⟩
  have zL : RealConverges z pc.weight := by simpa only [id] using L _ _ pc.weightL
  have qL j : RealConverges (fun t=>z t*Qr (σ t) j) (bv*v Gd j) := by
    have E := L _ _ (pc.valL j)
    simpa only [id,bvE] using E
  have atB j : RealConverges (fun t=>Qr (σ t) j) (bv/pc.weight*v Gd j) := by
    have E := recovery_limit_when_weight_positive _ _ _ _ pcp zL (qL j)
    have Eq : bv*v Gd j/pc.weight=bv/pc.weight*v Gd j := by grind only
    rwa [Eq] at E
  refine ⟨σ,ss,?_⟩
  by_cases zero : h=0
  · right
    have cN : c≠0 := by
      intro h
      rw [zero,h] at mass
      simp only [AwgnFieldToolkit.zero_mul] at mass
      have H : coordSize (fun _ : Fin (n+4)=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
      rw [H] at mass
      grind only
    have neg : c<0 := by grind only
    have kill k (k0 : k≤0) (cap : dot (fun j=>c*v Gd j) (fun j=>k*v Gd j)≤0) : k=0 := by
      rw [line_dot_product] at cap
      by_cases E : k=0
      · exact E
      · have P := AwgnFieldToolkit.mul_pos (AwgnFieldToolkit.mul_pos dp (show 0< -c by grind only))
          (show 0< -k by grind only)
        grind only
    have bvz : bv=0 := kill bv bv0 (normalized_relative_pair_score_nonpositive _ (fun t=>P (σ t)) (fun t=>Qr (σ t))
      w z K h pc.weight _ _ cross (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      hL zL (by rw [zero,AwgnFieldToolkit.zero_mul]) xL qL)
    have fz i : coefF i=0 := kill _ (fn i) (normalized_relative_pair_score_nonpositive _ (fun t=>P (σ t))
      (fun t=>Z (σ t) (F i)) w (fun _=>1) K h 1 _ _ (uF i)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only) hL (limit_const 1)
      (by rw [zero,AwgnFieldToolkit.zero_mul]) xL (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using L _ _ (fL i j)))
    exact ⟨c,neg,zero ▸ hL,xL,
      (fun j=>by simpa only [bvz,show (0:R)/pc.weight=0 by grind only,AwgnFieldToolkit.zero_mul] using atB j),
      (fun i j=>by simpa only [fz,AwgnFieldToolkit.zero_mul] using L _ _ (fL i j)),
      e,b,M,e0,b0,M0,eL,bL,ML,err,axis,coef⟩
  · left
    have hp : 0<h := by grind only
    have pL j : RealConverges (fun t=>P (σ t) j) (c/h*v Gd j) := by
      have E := recovery_limit_when_weight_positive _ _ _ _ hp hL (xL j)
      have Eq : c*v Gd j/h=c/h*v Gd j := by grind only
      rwa [Eq] at E
    let M : Nat→Fin (f+2)→Fin (n+4)→R := fun t=>Fin.cases (U (σ t)) (Fin.cases (V (σ t)) (fun i=>Z (σ t) (F i)))
    let value : Fin (f+2)→R := Fin.cases (c/h) (Fin.cases (bv/pc.weight) coefF)
    have n0 i : value i≤0 :=
      Fin.cases (motive:=fun i=>value i≤0) (by
        change c/h≤0
        have H := AwgnFieldToolkit.mul_nonneg (show 0≤ -c by grind only) (le_of_lt (inverse_positive_of_positive _ hp))
        grind only)
      (fun i=>Fin.cases (motive:=fun i=>value i.succ≤0) (by
        change bv/pc.weight≤0
        have H := AwgnFieldToolkit.mul_nonneg (show 0≤ -bv by grind only) (le_of_lt (inverse_positive_of_positive _ pcp))
        grind only) fn i) i
    let Rf : Nat→Fin (f+2)→Fin (n+4)→R := fun t=>Fin.cases (P (σ t)) (Fin.cases (Qr (σ t)) (fun i=>Z (σ t) (F i)))
    have Rl i j : RealConverges (fun t=>Rf t i j) (value i*v Gd j) :=
      Fin.cases (motive:=fun i=>RealConverges (fun t=>Rf t i j) (value i*v Gd j)) (pL j)
        (fun i=>Fin.cases (motive:=fun i=>RealConverges (fun t=>Rf t i.succ j) (value i.succ*v Gd j)) (atB j)
          (fun i=>L _ _ (fL i j)) i) i
    have RB i : RelativeScoreTail (fun t=>dot (V (σ t)) (Z (σ t) (F i)))
        (fun t=>dot (Qr (σ t)) (Z (σ t) (F i))) K := by
      have H := covering_simplex_external_relative pc (F i) (fg i) (fb i)
      obtain ⟨c,a,b,a0,b0,al,bl,d⟩ := H
      exact ⟨fun t=>c (σ t),fun t=>a (σ t),fun t=>b (σ t),fun t=>a0 _,fun t=>b0 _,L _ _ al,L _ _ bl,fun t=>d (σ t)⟩
    have swap i j :
        RelativeScoreTail (fun t=>dot (M t i) (M t j)) (fun t=>dot (Rf t i) (Rf t j)) K →
        RelativeScoreTail (fun t=>dot (M t j) (M t i)) (fun t=>dot (Rf t j) (Rf t i)) K :=
      relative_score_tail_swap_dot _ _ _ _ K
    have zrel (j : Fin (f+1)) : RelativeScoreTail (fun t=>dot (M t 0) (M t j.succ))
        (fun t=>dot (Rf t 0) (Rf t j.succ)) K := by
      exact Fin.cases (motive:=fun j=>RelativeScoreTail (fun t=>dot (M t 0) (M t j.succ))
        (fun t=>dot (Rf t 0) (Rf t j.succ)) K) cross uF j
    have rel i j (ne : i≠j) : RelativeScoreTail (fun t=>dot (M t i) (M t j)) (fun t=>dot (Rf t i) (Rf t j)) K := by
      revert ne
      refine Fin.cases ?_ (fun i=>?_) i
      · refine Fin.cases (fun H=>False.elim (H rfl)) (fun j _=>zrel j) j
      · refine Fin.cases (fun _=>swap 0 i.succ (zrel i)) (fun j=>?_) j
        refine Fin.cases (motive:=fun i=>i.succ≠j.succ→RelativeScoreTail (fun t=>dot (M t i.succ) (M t j.succ))
          (fun t=>dot (Rf t i.succ) (Rf t j.succ)) K) ?_ (fun a=>?_) i
        · refine Fin.cases (fun H=>False.elim (H rfl)) (fun b _=>RB b) j
        · refine Fin.cases (fun _=>swap (0:Fin (f+1)).succ a.succ.succ (RB a)) (fun b H=>?_) j
          have C := frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          exact relative_identity_score (fun t=>C _ _ _ (fg a) (fg b)
            (fun eq=>H (congrArg (fun k : Fin f=>k.succ.succ) (fi eq))))
    have score i j (ne : i≠j) : RealConverges (fun t=>dot (M t i) (M t j))
        (dot (fun k=>value i*v Gd k) (fun k=>value j*v Gd k)) :=
      relative_score_tail_limit (rel i j ne) (limit_dot _ _ _ _ (Rl i) (Rl j))
    have edges := target_dot_edges_of_compression M (fun _ (_ : Fin 0)=>0)
      (fun e=>dot (fun k=>value e.1*v Gd k) (fun k=>value e.2*v Gd k)) score
      (fun i j _=>by
        rw [show dot (fun _ : Fin 0=>(0:R)) (fun _=>0)=0 from AwgnFieldProjection.finSum_zero_size _,line_dot_product]
        have L := AwgnFieldToolkit.mul_nonneg (show 0≤ -value i by have H:=n0 i;grind only)
          (show 0≤ -value j by have H:=n0 j;grind only)
        have H := AwgnFieldToolkit.mul_nonneg (le_of_lt dp) L
        grind only)
    simpa only [Nat.sub_zero] using edges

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
