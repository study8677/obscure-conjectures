import AWGNProbedSimplexFamilyNegativeLineTargetRoutes
import AWGNFullSpanWithOneGuardRay
import AWGNSimplexRegularFirstHistoryFive
import AWGNThreeSimplexRankOneDoubleClosedFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 10000000 in
/-- Activate the proper regular support of a divergent simplex, retaining the last guard as a real normal direction. -/
theorem divergent_centered_simplex_with_guard_family_negative_line_first_seven {m n a b q f : Nat}
    (arity : Fin q→Nat)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (D : Fin b→CentroidBlock m)
    (ag : ∀ i,good (A i)) (dg : ∀ i,good (D i)) (ai : Function.Injective A) (di : Function.Injective D) (da : ∀ i j,D i≠A j)
    (B : (i : Fin q)→Fin (arity i+1)→CentroidBlock m) (bg : ∀ i j,good (B i j))
    (ba : ∀ i j k,B i j≠A k) (bd : ∀ i j k,B i j≠D k)
    (bb : ∀ i j,i≠j→∀ x y,B i x≠B j y)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R)
    (dz : ∀ i,ω (D i)=0) (bz : ∀ i j,ω (B i j)=0)
    (pa : SimplexCompactCovering W W0 Z o good A s K S v id)
    (ra : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v pa)
    (pb : ∀ i,SimplexCompactCovering W W0 Z o good (B i) s K S v id)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i))
    (fa : ∀ i j,F i≠A j) (fd : ∀ i j,F i≠D j) (fb : ∀ i j b,F i≠B j b)
    (gi : Function.Injective F)
    (L : CentroidBlock m) (Lg : good L) (Lz : ω L=0)
    (La : ∀ j,L≠A j) (Ld : ∀ j,L≠D j)
    (vv : 0<dot (v L) (v L))
    (bf : Fin f→R) (bf0 : ∀ i,bf i≤0)
    (FL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (bf i*v L j))
    (l : (i : Fin q)→Fin (arity i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (B i j)) (l i)=(fun _=>0))
    (wa : pa.weight=0)
    (bv : Fin q→R) (bv0 : ∀ i,bv i≤0) (bvE : ∀ i,(pb i).val=(fun j=>bv i*v L j))
    (r : Fin b→R) (rp : ∀ i,0<r i)
    (pv : pa.val=(fun j=> -(coordinates (fun i=>v (D i)) r j)))
    (ei : CoordinateIndependent (fun i : Fin a=>v (A i.succ)))
    (dI : CoordinateIndependent (fun i=>v (D i)))
    (orth : ∀ (i : Fin a) j,dot (v (A i.succ)) (v (D j))=0)
    (span : ∀ y : Fin (n+7)→R,(∀ i,dot (W0 i) y=0)→(∀ i : Fin a,dot (v (A i.succ)) y=0)→
      (∀ j,dot (v (D j)) y=0)→(∀ i j,dot (v (B i j)) y=0)→dot (v L) y≤0→
      ∃ c:R,c≤0 ∧ y=(fun j=>c*v L j)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ E,good E→RealConverges (fun t=>inv t E) (ω E)) →
    (∀ E,good E→∀ j,RealConverges (fun t=>inv t E*Z t E j) (v E j)) →
    let C : Fin ((a+1)+b)→CentroidBlock m := Fin.addCases A D
    let ref := joinVectors (fun i : Fin a=>v (A i.succ)) (fun i=>v (D i))
    ∃ act : ActivatedSimplexGuards W Z o good s K H Q S G fr C ref,
      ∃ Rn : Nat,∃ p : Fin Rn→Fin n,∃ hp : ∀ t,CoordinateIndependent (fun i=>W t (p i)),
      ∃ ρ : Fin Rn→Fin ((a+1)+b),(∀ i,o (p i)=C (ρ i)) ∧
      (∀ j,(∃ i,o j=C i)→∃ i,p i=j) ∧
      ∃ σ : Nat→Nat,StrictSteps σ ∧
      let τ := fun t=>act.σ (σ t)
      let U := fun t=>coordinates (fun i=>Z (τ t) (C i)) (act.θ (σ t))
      let P := fun t=>orthogonalResidual (fun i=>W (τ t) (p i)) (hp (τ t)) (U t)
      let V := fun t i=>coordinates (fun j=>Z (τ t) (B i j)) ((pb i).α (τ t))
      let Qr := fun t i=>orthogonalResidual (fun j=>W (τ t) ((pb i).p j)) ((pb i).h (τ t)) (V t i)
      ∃ h c : R,0≤h ∧ c≤0 ∧ h+coordSize (fun j=>c*v L j)=1 ∧
      RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0) h ∧
      (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0*P t j) (c*v L j)) ∧
      (let Aₛ : Nat→Fin ((q+f)+1)→Fin (n+7)→R := fun t=>Fin.cases (U t) (Fin.addCases (V t) (fun i=>Z (τ t) (F i)))
       let Pₛ : Nat→Fin ((q+f)+1)→Fin (n+7)→R := fun t=>Fin.cases (P t) (Fin.addCases (Qr t) (fun i=>Z (τ t) (F i)))
       let wₛ : Fin ((q+f)+1)→R := Fin.cases h (Fin.addCases (fun i=>(pb i).weight) (fun _ : Fin f=>1))
       let cₛ : Fin ((q+f)+1)→R := Fin.cases c (Fin.addCases bv bf)
       HasTargetDotEdges ((q+f)+1) Aₛ ∨
       ∃ i,wₛ i=0 ∧ cₛ i<0 ∧ ∀ j,j≠i→0<wₛ j ∧ cₛ j=0 ∧ ∀ a,RealConverges (fun t=>Pₛ t j a) 0) ∧
      (∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0*
        orthogonalResidual (W (τ t)) (fr.2.2.2.2.2.2.2.1 (τ t)) (U t) j) (c*v L j)) ∧
      (h=0→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0*
        inv (τ t) L*(K-dot (U t) (Z (τ t) L))) (-(dot (fun j=>c*v L j) (v L)))) := by
  classical
  intro inv invL vL C ref
  let E := fun i : Fin a=>v (A i.succ)
  let V := fun i=>v (D i)
  have EI : CoordinateIndependent ref :=
    AwgnFieldProjection.independent_orthogonal_join E V ei dI orth
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have wn D (g : good D) i : dot (W0 i) (v D)=0 := geom.2.1 D g _ _ (fun t=>le_of_lt (compact_weight_positive _ _))
    (fun t=>compact_weight_profile_mass _ _) (vL D g) i
  have EW i j : dot (W0 i) (ref j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (ref j)=0)
    (fun j=>by simpa only [ref,joinVectors,Fin.addCases_left] using wn _ (ag j.succ) i)
    (fun j=>by simpa only [ref,joinVectors,Fin.addCases_right] using wn _ (dg j) i) j
  have gC i : good (C i) := Fin.addCases (motive:=fun i=>good (C i))
    (fun i=>by simpa only [C,Fin.addCases_left] using ag i)
    (fun j=>by simpa only [C,Fin.addCases_right] using dg j) i
  have iC : Function.Injective C := fin_join_injective_disjoint A D ai di (fun j i=>Ne.symm (da i j))
  obtain ⟨act⟩ := physical_simplex_first_regular_activation W W0 geom.1 WL Z o good s K H Q S G fr K0 sp
    A D ag dg iC v pa wa ra 0 (fun i : Fin a=>i.succ) r rp pv EI EW
    (fun i=>vL _ (dg i)) (fun i=>by simpa only [dz] using invL _ (dg i)) da
  let τ := act.σ
  have ts := act.ss
  let recov := fun (Y : Nat→R) (b : R) (h : RealConverges Y b)=>limit_along_strict_steps Y b h τ ts
  let frτ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
  let pτ := fun i=>(pb i).rebase τ ts
  have dis' P (qa : ∀ i,P≠A i) (qd : ∀ i,P≠D i) j : P≠C j :=
    Fin.addCases (motive:=fun j=>P≠C j)
      (fun i=>by simpa only [C,Fin.addCases_left] using qa i)
      (fun j=>by simpa only [C,Fin.addCases_right] using qd j) j
  have kills y yw (yo : ∀ i,dot (ref i) y=0) yb hy := span y yw
    (fun i=>by simpa only [ref,joinVectors,Fin.addCases_left] using yo (Fin.castAdd b i))
    (fun j=>by simpa only [ref,joinVectors,Fin.addCases_right,V] using yo (Fin.natAdd a j)) yb hy
  obtain ⟨rn,p,loc,po,pi,co,_,hp⟩ :=
    selected_union_owner_frame W fr.2.2.2.2.2.2.2.1 o C (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  obtain ⟨σ,ss,h,c,h0,cn,mc,hL,xL,terminal,e,b,M,e0,b0,M0,eL,bL,ML,err,axis,coef,glob,defL⟩ := probed_simplex_family_bounded_or_divergent_negative_line arity
    (fun t=>W (τ t)) W0 (fun i j=>recov _ _ (WL i j)) (fun t=>Z (τ t)) o good (fun t=>s (τ t))
    K H Q S G (fun t=>sp (τ t)) frτ C gC (fun i j e=>iC e) p loc pi po co (fun t=>hp (τ t))
    act.θ act.tp act.tm act.rate ref B bg (fun i j=>dis' _ (ba i j) (bd i j)) bb v ω bz l lp lz
    L Lg (dis' L La Ld) Lz kills pτ bv bv0 bvE F fg (fun i=>dis' _ (fa i) (fd i)) fb gi bf bf0
    (fun i j=>recov _ _ (FL i j)) vv act.probe
    (fun D h=>recov _ _ (invL D h)) (fun D h j=>recov _ _ (vL D h j))
  exact ⟨act,rn,p,hp,loc,po,co,σ,ss,h,c,h0,cn,mc,hL,xL,terminal,glob,defL⟩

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
