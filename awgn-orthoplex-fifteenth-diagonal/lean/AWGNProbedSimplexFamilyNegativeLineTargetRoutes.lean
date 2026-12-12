import AWGNSimplexFamilyProbedMergeCompactNegativeLine
import AWGNCompactOneSidedLineFamily
import AWGNOneSidedMacroLine
import AWGNPhysicalCenteredSimplexPacketFive
import AWGNNestedMacroCrossDeficitDominates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem probed_simplex_family_bounded_or_divergent_negative_line {m n r a e k f d : Nat} (arity : Fin k→Nat)
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t)
    (frame : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : ∀ i j,A i=A j→i=j)
    (p : Fin r→Fin n) (ρ : Fin r→Fin a) (pi : ∀ i j,p i=p j→i=j)
    (po : ∀ i,o (p i)=A (ρ i)) (co : ∀ i,(∃ j,o i=A j)→∃ q,p q=i)
    (hp : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (γ : Nat→Fin a→R) (γp : ∀ t i,0<γ t i) (γm : ∀ t,finSum (γ t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*γ t j/γ t i) 0)
    (E : Fin e→Fin d→R) (B : (j : Fin k)→Fin (arity j+1)→CentroidBlock m)
    (bg : ∀ j i,good (B j i)) (bd : ∀ j i a,B j i≠A a)
    (bb : ∀ i j,i≠j→∀ u w,B i u≠B j w)
    (v : CentroidBlock m→Fin d→R) (ω : CentroidBlock m→R)
    (bz : ∀ j i,ω (B j i)=0)
    (l : (j : Fin k)→Fin (arity j+1)→R) (lp : ∀ j i,0<l j i)
    (lz : ∀ j,coordinates (fun i=>v (B j i)) (l j)=(fun _=>0))
    (Gd : CentroidBlock m) (gg : good Gd) (gd : ∀ i,Gd≠A i) (gz : ω Gd=0)
    (span : ∀ x : Fin d→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
       (∀ j i,dot (v (B j i)) x=0)→dot (v Gd) x≤0→∃ c:R,c≤0 ∧ x=(fun j=>c*v Gd j))
    (pc : ∀ i,SimplexCompactCovering W W0 Z o good (B i) s K S v id)
    (bv : Fin k→R) (bv0 : ∀ i,bv i≤0) (bvE : ∀ i,(pc i).val=(fun j=>bv i*v Gd j))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fa : ∀ i j,F i≠A j)
    (fb : ∀ i j l,F i≠B j l) (fi : Function.Injective F)
    (coefF : Fin f→R) (fn : ∀ i,coefF i≤0)
    (fL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (coefF i*v Gd j))
    (dp : 0<dot (v Gd) (v Gd)) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (γ t)
    let P := fun t=>orthogonalResidual (fun i=>W t (p i)) (hp t) (U t)
    let V := fun t k=>coordinates (fun i=>Z t (B k i)) ((pc k).α t)
    let Qr := fun t k=>orthogonalResidual (fun i=>W t ((pc k).p i)) ((pc k).h t) (V t k)
    let hw := frame.2.2.2.2.2.2.2.1
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ t i,dot (E i) (orthogonalResidual (W t) (hw t) (U t))=0) →
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ h c : R,0≤h ∧ c≤0 ∧
      h+coordSize (fun j=>c*v Gd j)=1 ∧
      RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0) h ∧
      (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0*P (σ t) j) (c*v Gd j)) ∧
      (let Aₛ : Nat→Fin ((k+f)+1)→Fin d→R := fun t=>Fin.cases (U (σ t)) (Fin.addCases (V (σ t)) (fun i=>Z (σ t) (F i)))
       let Pₛ : Nat→Fin ((k+f)+1)→Fin d→R := fun t=>Fin.cases (P (σ t)) (Fin.addCases (Qr (σ t)) (fun i=>Z (σ t) (F i)))
       let wₛ : Fin ((k+f)+1)→R := Fin.cases h (Fin.addCases (fun i=>(pc i).weight) (fun _ : Fin f=>1))
       let cₛ : Fin ((k+f)+1)→R := Fin.cases c (Fin.addCases bv coefF)
       HasTargetDotEdges ((k+f)+1) Aₛ ∨
       ∃ i,wₛ i=0 ∧ cₛ i<0 ∧ ∀ j,j≠i→0<wₛ j ∧ cₛ j=0 ∧ ∀ a,RealConverges (fun t=>Pₛ t j a) 0) ∧
        ∃ a b M : Nat→R,(∀ t,0≤a t) ∧ (∀ t,0≤b t) ∧ (∀ t,0≤M t) ∧
          RealConverges a 0 ∧ RealConverges (fun t=>b t/s (σ t)) S ∧ RealConverges M 0 ∧
          (∀ t D,good D→(∀ i,D≠A i)→dot (U (σ t)) (Z (σ t) D)≤K ∧
            realAbs (dot (U (σ t)) (Z (σ t) D)-dot (P (σ t)) (Z (σ t) D))≤a t*(K-dot (U (σ t)) (Z (σ t) D))) ∧
          (∀ t i,(∀ j,o i≠A j)→realAbs (dot (W (σ t) i) (P (σ t)))≤b t*(K-dot (U (σ t)) (Z (σ t) (o i)))) ∧
          (∀ t i,s (σ t)*realAbs (projectionCoefficients (fun k=>W (σ t) (p k)) (hp (σ t)) (U (σ t)) i)
            ≤M t*γ (σ t) (ρ i)) ∧
          (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0*
            orthogonalResidual (W (σ t)) (hw (σ t)) (U (σ t)) j) (c*v Gd j)) ∧
          (h=0→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0*
            inv (σ t) Gd*(K-dot (U (σ t)) (Z (σ t) Gd))) (-(dot (fun j=>c*v Gd j) (v Gd)))) := by
  intro U P V Qr hw inv probe invL vl
  obtain ⟨σ,ss,h,c,h0,cn,mc,hL,xL,e,b,M,M0,ML,e0,b0,eL,bL,err,axis,coef,global⟩ :=
    simplex_family_probed_merge_compact_negative_line arity W W0 WL Z o good s K H Q S G sp frame
      A ag ai p ρ pi po co hp γ γp γm rate E B bg bd v ω bz l lp lz Gd gg gd gz span probe invL vl
  let L := fun (a : Nat→R) (d : R) (D : RealConverges a d)=>limit_along_strict_steps a d D σ ss
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0
  let z := fun t k=>compactSiteWeight (fun _ : Fin 1=>Qr (σ t) k) 0
  have eB t : s (σ t)*(b t/s (σ t))=b t := by
    have h := AwgnFieldToolkit.div_mul_cancel (a:=b t) (show s (σ t)≠0 by have X:=sp (σ t);grind only)
    grind only
  have cross k : RelativeScoreTail (fun t=>dot (U (σ t)) (V (σ t) k)) (fun t=>dot (P (σ t)) (Qr (σ t) k)) K := by
    let Y := fun t i=>Z (σ t) (B k i)
    let T := fun t i=>W (σ t) ((pc k).p i)
    let coeff := fun t=>projectionCoefficients (T t) ((pc k).h (σ t)) (V (σ t) k)
    apply two_owner_external_cross_tail (fun t=>U (σ t)) (fun t=>P (σ t)) Y (fun t=>(pc k).α (σ t))
      (fun t i=>le_of_lt ((pc k).ap _ i)) (fun t=>(pc k).am _) T coeff (pc k).loc K S e (fun t=>s (σ t))
      (fun t=>b t/s (σ t)) (fun t=>(pc k).coef (σ t)) e0 (fun t=>le_of_lt (sp _))
      (fun t=>frame_div_nonnegative _ _ (b0 _) (sp _)) (fun t=>(pc k).coef0 _) eL bL (L _ _ (pc k).coefL)
      (fun t i=>(err t _ (bg k i) (bd k i)).1) (fun t i=>(err t _ (bg k i) (bd k i)).2) ?_ (fun t i=>(pc k).budget (σ t) i)
    intro t i
    rw [eB,dot_comm (P (σ t))]
    have H := axis t ((pc k).p i) (fun j=>by rw [(pc k).po];exact bd k _ j)
    rwa [(pc k).po] at H
  have uF i : RelativeScoreTail (fun t=>dot (U (σ t)) (Z (σ t) (F i))) (fun t=>dot (P (σ t)) (Z (σ t) (F i))) K :=
    ⟨fun t=>(err t _ (fg i) (fa i)).1,e,fun _=>0,e0,fun _=>AwgnFieldToolkit.le_refl,eL,limit_const 0,
      fun t=>by rw [AwgnFieldToolkit.add_zero];exact (err t _ (fg i) (fa i)).2⟩
  let TA : Nat→Fin (k+f)→Fin d→R := fun t=>Fin.addCases (V (σ t)) (fun i=>Z (σ t) (F i))
  let TP : Nat→Fin (k+f)→Fin d→R := fun t=>Fin.addCases (Qr (σ t)) (fun i=>Z (σ t) (F i))
  let Aₛ : Nat→Fin ((k+f)+1)→Fin d→R := fun t=>Fin.cases (U (σ t)) (TA t)
  let Pₛ : Nat→Fin ((k+f)+1)→Fin d→R := fun t=>Fin.cases (P (σ t)) (TP t)
  let wgt : Fin ((k+f)+1)→R := Fin.cases h (Fin.addCases (fun i=>(pc i).weight) (fun _ : Fin f=>1))
  let val : Fin ((k+f)+1)→R := Fin.cases c (Fin.addCases bv coefF)
  let wₛ : Nat→Fin ((k+f)+1)→R := fun t=>Fin.cases (w t) (Fin.addCases (z t) (fun _ : Fin f=>1))
  have hwt t i : 0≤wₛ t i := Fin.cases (motive:=fun i=>0≤wₛ t i)
    (le_of_lt (compact_weight_positive _ _)) (fun i=>Fin.addCases (motive:=fun i=>0≤wₛ t i.succ)
      (fun j=>by simpa only [wₛ,Fin.cases_succ,Fin.addCases_left] using le_of_lt (compact_weight_positive (fun _ : Fin 1=>Qr (σ t) j) 0))
      (fun j=>by simp only [wₛ,Fin.cases_succ,Fin.addCases_right];grind only) i) i
  have hw0 i : 0≤wgt i := Fin.cases (motive:=fun i=>0≤wgt i) h0
    (fun i=>Fin.addCases (motive:=fun i=>0≤wgt i.succ)
      (fun j=>by simpa only [wgt,Fin.cases_succ,Fin.addCases_left] using (pc j).weight0)
      (fun j=>by simp only [wgt,Fin.cases_succ,Fin.addCases_right];grind only) i) i
  have vc i : val i≤0 := Fin.cases (motive:=fun i=>val i≤0) cn
    (fun i=>Fin.addCases (motive:=fun i=>val i.succ≤0)
      (fun j=>by simpa only [val,Fin.cases_succ,Fin.addCases_left] using bv0 j)
      (fun j=>by simpa only [val,Fin.cases_succ,Fin.addCases_right] using fn j) i) i
  have ww i : RealConverges (fun t=>wₛ t i) (wgt i) := Fin.cases (motive:=fun i=>RealConverges (fun t=>wₛ t i) (wgt i)) hL
    (fun i=>Fin.addCases (motive:=fun i=>RealConverges (fun t=>wₛ t i.succ) (wgt i.succ))
      (fun j=>by simpa only [wₛ,wgt,Fin.cases_succ,Fin.addCases_left,z,Qr,V,id] using L _ _ (pc j).weightL)
      (fun j=>by simpa only [wₛ,wgt,Fin.cases_succ,Fin.addCases_right] using limit_const (1:R)) i) i
  have xx i a : RealConverges (fun t=>wₛ t i*Pₛ t i a) (val i*v Gd a) := Fin.cases (motive:=fun i=>RealConverges (fun t=>wₛ t i*Pₛ t i a) (val i*v Gd a)) (xL a)
    (fun i=>Fin.addCases (motive:=fun i=>RealConverges (fun t=>wₛ t i.succ*Pₛ t i.succ a) (val i.succ*v Gd a))
      (fun j=>by simpa only [wₛ,Pₛ,TP,val,Fin.cases_succ,Fin.addCases_left,z,Qr,V,id,bvE] using L _ _ ((pc j).valL a))
      (fun j=>by simpa only [wₛ,Pₛ,TP,val,Fin.cases_succ,Fin.addCases_right,Lean.Grind.Semiring.one_mul] using L _ _ (fL j a)) i) i
  have hm i : wgt i=0→∃ j,val i*v Gd j≠0 := by
    refine Fin.cases (motive:=fun i=>wgt i=0→∃ j,val i*v Gd j≠0) ?_ ?_ i
    · intro E
      change h=0 at E
      apply Classical.byContradiction
      intro C
      have eq : (fun j=>c*v Gd j)=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun n=>C ⟨j,n⟩))
      rw [E,eq] at mc
      have Z : coordSize (fun _ : Fin d=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
      rw [Z,AwgnFieldToolkit.add_zero] at mc
      grind only
    · intro i
      refine Fin.addCases (motive:=fun i=>wgt i.succ=0→∃ j,val i.succ*v Gd j≠0) ?_ ?_ i
      · intro j E
        have W : (pc j).weight=0 := by simpa only [wgt,Fin.cases_succ,Fin.addCases_left] using E
        obtain ⟨l,hl⟩ := physical_covering_val_nonzero_of_weight_zero (pc j) W
        exact ⟨l,by simpa only [val,Fin.cases_succ,Fin.addCases_left,bvE] using hl⟩
      · intro j E
        have bad : (1:R)=0 := by simpa only [wgt,Fin.cases_succ,Fin.addCases_right] using E
        grind only
  have rebase (X Y : Nat→R) (q : RelativeScoreTail X Y K) :
      RelativeScoreTail (fun t=>X (σ t)) (fun t=>Y (σ t)) K := by
    obtain ⟨c,a,b,a0,b0,al,bl,d⟩ := q
    exact ⟨fun t=>c (σ t),fun t=>a (σ t),fun t=>b (σ t),fun t=>a0 _,fun t=>b0 _,L _ _ al,L _ _ bl,fun t=>d (σ t)⟩
  have swap (X Y A B : Nat→Fin d→R) := relative_score_tail_swap_dot X Y A B K
  have relB i j (ne : i≠j) : RelativeScoreTail (fun t=>dot (TA t i) (TA t j)) (fun t=>dot (TP t i) (TP t j)) K := by
    revert ne
    refine Fin.addCases (motive:=fun i=>i≠j→RelativeScoreTail (fun t=>dot (TA t i) (TA t j)) (fun t=>dot (TP t i) (TP t j)) K) ?_ ?_ i
    · intro a
      refine Fin.addCases (motive:=fun j=>Fin.castAdd f a≠j→RelativeScoreTail (fun t=>dot (TA t (Fin.castAdd f a)) (TA t j))
        (fun t=>dot (TP t (Fin.castAdd f a)) (TP t j)) K) ?_ ?_ j
      · intro b ne
        have ne' : b≠a := fun e=>ne (by rw [e])
        simpa only [TA,TP,Fin.addCases_left,V,Qr,id] using rebase _ _
          (covering_simplex_relative_cross (pc a) (pc b) (bg b) (bb b a ne') (fun t=>le_of_lt (sp t)))
      · intro b _
        simpa only [TA,TP,Fin.addCases_left,Fin.addCases_right,V,Qr,id] using rebase _ _
          (covering_simplex_external_relative (pc a) (F b) (fg b) (fb b a))
    · intro a
      refine Fin.addCases (motive:=fun j=>Fin.natAdd k a≠j→RelativeScoreTail (fun t=>dot (TA t (Fin.natAdd k a)) (TA t j))
        (fun t=>dot (TP t (Fin.natAdd k a)) (TP t j)) K) ?_ ?_ j
      · intro b _
        simpa only [TA,TP,Fin.addCases_left,Fin.addCases_right,V,Qr,id] using
          swap _ _ _ _ (rebase _ _ (covering_simplex_external_relative (pc b) (F a) (fg a) (fb a b)))
      · intro b ne
        have C := frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        simpa only [TA,TP,Fin.addCases_right] using relative_identity_score
          (fun t=>C (σ t) _ _ (fg a) (fg b) (fun h=>ne (congrArg (Fin.natAdd k) (fi h))))
  have mix j : RelativeScoreTail (fun t=>dot (U (σ t)) (TA t j)) (fun t=>dot (P (σ t)) (TP t j)) K :=
    Fin.addCases (motive:=fun j=>RelativeScoreTail (fun t=>dot (U (σ t)) (TA t j)) (fun t=>dot (P (σ t)) (TP t j)) K)
      (fun j=>by simpa only [TA,TP,Fin.addCases_left] using cross j)
      (fun j=>by simpa only [TA,TP,Fin.addCases_right] using uF j) j
  have r i j (ne : i≠j) : RelativeScoreTail (fun t=>dot (Aₛ t i) (Aₛ t j)) (fun t=>dot (Pₛ t i) (Pₛ t j)) K := by
    revert ne
    refine Fin.cases (motive:=fun i=>i≠j→RelativeScoreTail (fun t=>dot (Aₛ t i) (Aₛ t j)) (fun t=>dot (Pₛ t i) (Pₛ t j)) K) ?_ ?_ i
    · refine Fin.cases (motive:=fun j=>0≠j→RelativeScoreTail (fun t=>dot (Aₛ t 0) (Aₛ t j)) (fun t=>dot (Pₛ t 0) (Pₛ t j)) K)
        (fun h=>(h rfl).elim) (fun j _=>mix j) j
    · intro i
      refine Fin.cases (motive:=fun j=>i.succ≠j→RelativeScoreTail (fun t=>dot (Aₛ t i.succ) (Aₛ t j)) (fun t=>dot (Pₛ t i.succ) (Pₛ t j)) K)
        (fun _=>swap _ _ _ _ (mix i)) (fun j e=>relB i j (fun E=>e (congrArg Fin.succ E))) j
  have gl : RelativeScoreTail (fun t=>dot (U (σ t)) (Z (σ t) Gd)) (fun t=>dot (P (σ t)) (Z (σ t) Gd)) K :=
    ⟨fun t=>(err t _ gg gd).1,e,fun _=>0,e0,fun _=>AwgnFieldToolkit.le_refl,eL,limit_const 0,
      fun t=>by rw [AwgnFieldToolkit.add_zero];exact (err t _ gg gd).2⟩
  have defL (hz : h=0) := nested_fine_macro_deficit_limit
    (fun t=>U (σ t)) (fun t=>Z (σ t) Gd) (fun t=>P (σ t)) (fun t=>Z (σ t) Gd)
    w (fun t=>inv (σ t) Gd) K (fun j=>c*v Gd j) (v Gd)
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
    (hz ▸ hL) (by simpa only [gz] using L _ _ (invL Gd gg))
    xL (fun j=>L _ _ (vl Gd gg j)) gl
  exact ⟨σ,ss,h,c,h0,cn,mc,hL,xL,
    compact_one_sided_line_family_routes (v Gd) dp Aₛ Pₛ K wₛ wgt val hwt hw0 vc ww xx hm r,
    e,b,M,e0,b0,M0,eL,bL,ML,err,axis,coef,global,defL⟩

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
