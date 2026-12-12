import AWGNPreparedFamilyPrependFullSpan
import AWGNHeightEightWitnessUnbase
import AWGNOneMacroHistorySolveSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem prepared_single_merge_retained_cover_full_span {m n f e a b : Nat}
    {base : List (CentroidBlock m)} {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R}
    (fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (F : Fin f→CentroidBlock m) (y : Fin f→Fin (n+7)→R)
    (A : Fin (a+1)→CentroidBlock m) (ag : ∀ i,A i∈base) (ai : Function.Injective A)
    (B : Fin (b+1)→CentroidBlock m) (bg : ∀ i,B i∈base)
    (ba : ∀ i j,B i≠A j) (bz : ∀ i,ω (B i)=0)
    (l : Fin (b+1)→R) (lp : ∀ i,0<l i) (lz : coordinates (fun i=>v (B i)) l=(fun _=>0))
    (C : SimplexCompactCovering W W0 Z o (fun D=>D∈base) B s K S v id)
    (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (E : Fin e→Fin (n+7)→R) (ei : CoordinateIndependent E)
    (ew : ∀ i j,dot (W0 i) (E j)=0) (ey : ∀ i j,dot (E i) (y j)=0)
    (size : e+b=7)
    (et : ∀ i (j : Fin b),dot (E i) (v (B j.succ))=0) (ep : ∀ i,dot (E i) C.val=0)
    (ti : CoordinateIndependent (fun a : Fin b=>v (B a.succ)))
    (tw : ∀ i (a : Fin b),dot (W0 i) (v (B a.succ))=0)
    (ty : ∀ (a : Fin b) j,dot (v (B a.succ)) (y j)=0)
    (tc : ∀ a : Fin b,dot (v (B a.succ)) C.val=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (sp : ∀ t,0<s t)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (θ : Nat→Fin (a+1)→R) (tp : ∀ t i,0<θ t i) (tm : ∀ t,finSum (θ t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*θ t j/θ t i) 0)
    (probe : ∀ t i,dot (E i) (orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t)
      (coordinates (fun j=>Z t (A j)) (θ t)))=0) :
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z F (2+f)) := by
  let good := fun D=>D∈base
  obtain ⟨k,p,loc,po,pi,co,_,hp⟩ := selected_union_owner_frame W fr.2.2.2.2.2.2.2.1 o A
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
  let T := fun a : Fin b=>v (B a.succ)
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
  have core j : dot (v (B j)) x=0 := positive_dependency_polar_is_orthogonal
    (fun j=>v (B j)) l lp lz x (fun j=>pol _ (bg j) (ba j) (bz j)) j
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
  let pc := C.rebase σ ss
  let Kp := pc.asPrepared (fun t=>sp (σ t))
  exact prepared_family_prepend_full_span (fun _ : Fin 1=>b) W Z o good s K S σ ss (fun t=>sp (σ t))
    A ag (fun _=>B) (fun _=>bg) (fun _ a b=>Ne.symm (ba b a)) (fun i j ne=>False.elim (ne (Subsingleton.elim i j)))
    (fun t=>θ (σ t)) (fun t _=>pc.α t) (fun t u=>le_of_lt (tp _ u)) (fun t=>tm _)
    (fun t _ u=>le_of_lt (pc.ap t u)) (fun t _=>pc.am t) PB (fun _=>Kp) F fg fa (fun i _=>fb i)
    cap x Ω xn (fun _=>pc.val) (fun _=>pc.weight) (fun _=>physical_covering_val_nonzero_of_weight_zero pc)
    y (fun i j=>Lσ _ _ (yl i j)) N ni (norm _ xW xE (fun i=>core i.succ))
    (fun _=>norm _ pc.Wval ep tc) (fun i=>norm _ (fun a=>geom.2.2 _ (fg i) _ (yl i) a) (fun a=>ey a i) (fun a=>ty a i))
    qL xl (fun _=>pc.weightL) (fun _=>pc.valL)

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
