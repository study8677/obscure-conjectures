import AWGNPreparedFamilyPrependFullSpan
import AWGNHeightEightWitnessUnbase
import AWGNOneMacroHistorySolveSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem prepared_single_merge_retained_family_full_span {m n f e a b q : Nat}
    {base : List (CentroidBlock m)} {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R}
    (fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (F : Fin f→CentroidBlock m) (y : Fin f→Fin (n+7)→R)
    (A : Fin (a+1)→CentroidBlock m) (ag : ∀ i,A i∈base) (ai : Function.Injective A)
    (k : Fin q→Nat) (B : (i : Fin q)→Fin (k i+1)→CentroidBlock m)
    (bg : ∀ i j,B i j∈base)
    (ba : ∀ i j a,B i j≠A a)
    (bd : ∀ i j,i≠j→∀ a a',B i a≠B j a')
    (bz : ∀ i j,ω (B i j)=0)
    (l : (i : Fin q)→Fin (k i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (B i j)) (l i)=(fun _=>0))
    (C : (i : Fin q)→SimplexCompactCovering W W0 Z o (fun D=>D∈base) (B i) s K S v id)
    (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j a,F i≠B j a)
    (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (E : Fin e→Fin (n+7)→R) (ei : CoordinateIndependent E)
    (ew : ∀ i j,dot (W0 i) (E j)=0) (ey : ∀ i j,dot (E i) (y j)=0)
    (size : e+b=7)
    (pick : Fin b→Sigma (fun i : Fin q=>Fin (k i+1)))
    (et : ∀ i j,dot (E i) (v (B (pick j).1 (pick j).2))=0)
    (ep : ∀ i j,dot (E i) (C j).val=0)
    (ti : CoordinateIndependent (fun j=>v (B (pick j).1 (pick j).2)))
    (tw : ∀ i j,dot (W0 i) (v (B (pick j).1 (pick j).2))=0)
    (ty : ∀ j i,dot (v (B (pick j).1 (pick j).2)) (y i)=0)
    (tc : ∀ i j,dot (v (B (pick i).1 (pick i).2)) (C j).val=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (sp : ∀ t,0<s t)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (θ : Nat→Fin (a+1)→R) (tp : ∀ t i,0<θ t i) (tm : ∀ t,finSum (θ t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*θ t j/θ t i) 0)
    (probe : ∀ t i,dot (E i) (orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t)
      (coordinates (fun j=>Z t (A j)) (θ t)))=0) :
    Nonempty (DependentSizedSubtargetWitness (q+1) (fun D=>D∈base) Z F ((q+1)+f)) := by
  let good := fun D=>D∈base
  obtain ⟨_,p,loc,po,pi,co,_,hp⟩ := selected_union_owner_frame W fr.2.2.2.2.2.2.2.1 o A
    (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  obtain ⟨σ,ss,Ω,x,wL,xL,_,xM,xW,xE,pol,PB,eq⟩ :=
    compact_prepared_merge_without_opponent W W0 WL Z o good s K H Q S G sp fr A ag
      (fun _ _ h=>ai h) p loc pi po co hp θ tp tm rate E v ω probe iw iv
  let Lσ := fun (u : Nat→R) (x : R) (h : RealConverges u x)=>limit_along_strict_steps u x h σ ss
  let U := fun t=>coordinates (fun i=>Z (σ t) (A i)) (θ (σ t))
  let P := fun t=>orthogonalResidual (fun i=>W (σ t) (PB.p i)) (PB.hp t) (U t)
  let P' := fun t=>orthogonalResidual (fun i=>W (σ t) (p i)) (hp (σ t)) (U t)
  have ZE : P=P' := funext eq
  let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  have qL : RealConverges q Ω := by dsimp only [q]; rw [ZE]; exact wL
  have xl j : RealConverges (fun t=>q t*P t j) (x j) := by dsimp only [q];rw [ZE];exact xL j
  let T := fun a : Fin b=>v (B (pick a).1 (pick a).2)
  let D := joinVectors E T
  let Head := joinVectors W0 D
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have Di : CoordinateIndependent D := AwgnFieldProjection.independent_orthogonal_join _ _ ei ti et
  have Dw i j : dot (W0 i) (D j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (D j)=0)
    (fun j=>by simpa only [D,joinVectors,Fin.addCases_left] using ew i j)
    (fun j=>by simpa only [D,joinVectors,Fin.addCases_right,T] using tw i j) j
  have HI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 Di Dw
  have len : n+7=n+(e+b) := by omega
  let N := fun a : Fin (n+7)=>Head (Fin.cast len a)
  have ni : CoordinateIndependent N := independent_rows_cast len Head HI
  have core j : dot (T j) x=0 :=
    positive_dependency_polar_is_orthogonal (fun z=>v (B (pick j).1 z)) (l (pick j).1)
      (lp (pick j).1) (lz (pick j).1) x
      (fun z=>pol _ (bg _ z) (ba _ z) (bz _ z)) (pick j).2
  have norm z (zw : ∀ i,dot (W0 i) z=0) (ze : ∀ i,dot (E i) z=0) (zt : ∀ i,dot (T i) z=0) a :
      dot (N a) z=0 := Fin.addCases (motive:=fun a=>dot (Head a) z=0)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using zw a)
    (fun a=>Fin.addCases (motive:=fun a=>dot (Head (Fin.natAdd n a)) z=0)
      (fun a=>by simpa only [Head,D,joinVectors,Fin.addCases_right,Fin.addCases_left] using ze a)
      (fun a=>by simpa only [Head,D,joinVectors,Fin.addCases_right] using zt a) a) (Fin.cast len a)
  have cap t i j (ne : i≠j) : dot (Z (σ t) (F i)) (Z (σ t) (F j))≤K :=
    fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (fg i) (fg j) (fun eq=>ne (fi eq))
  have xn (xz : Ω=0) : ∃ i,x i≠0 := by
    apply Classical.byContradiction
    intro no
    have z : x=(fun _=>0) := funext (fun i=>Classical.byContradiction (fun e=>no ⟨i,e⟩))
    rw [xz,z] at xM
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at xM
    grind only
  let pc := fun j=>(C j).rebase σ ss
  let Kp := fun j=>(pc j).asPrepared (fun t=>sp (σ t))
  exact prepared_family_prepend_full_span k W Z o good s K S σ ss (fun t=>sp (σ t))
    A ag B bg (fun j a b=>Ne.symm (ba j b a)) bd
    (fun t=>θ (σ t)) (fun t j=>(pc j).α t) (fun t u=>le_of_lt (tp _ u)) (fun t=>tm _)
    (fun t j u=>le_of_lt ((pc j).ap t u)) (fun t j=>(pc j).am t) PB Kp F fg fa fb
    cap x Ω xn (fun j=>(pc j).val) (fun j=>(pc j).weight) (fun j=>physical_covering_val_nonzero_of_weight_zero (pc j))
    y (fun i j=>Lσ _ _ (yl i j)) N ni (norm _ xW xE core)
    (fun j=>norm _ (pc j).Wval (ep · j) (tc · j))
    (fun i=>norm _ (fun a=>geom.2.2 _ (fg i) _ (yl i) a) (fun a=>ey a i) (fun a=>ty a i))
    qL xl (fun j=>(pc j).weightL) (fun j=>(pc j).valL)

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
