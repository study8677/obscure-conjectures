import AWGNDoubleHistoryRetuneCore
import AWGNRetunedMergeInheritsActualRates
import AWGNMultistageRegularFullActivation
import AWGNWeightedRatesFromEitherNestedGauge

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_pos le_of_lt div_mul_cancel le_trans mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

set_option maxHeartbeats 15500000 in
theorem multistage_double_history_retune_from_actual_rates {m n a b h k d : Nat}
    (W : Nat→Fin n→Fin d→R)
    (E : Fin h→Fin d→R) (F : Fin k→Fin d→R) (q : Fin d→R)
    (EInd : CoordinateIndependent (Fin.cases q (joinVectors E F)))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m) (i₀ : Fin a)
    (sg : ∀ i,good (Fin.addCases A B i))
    (dist : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) A B))
    (s κ g u v : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (gp : ∀ t,0<g t) (κp : ∀ t,0<κ t) (up : ∀ t,0<u t) (vp : ∀ t,0<v t)
    (gap : RealConverges (fun t=>g t/κ t) 0) (gapB : RealConverges (fun t=>v t/u t) 0)
    (α : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R) (β : Nat→Fin b→R) (D' : Nat→Fin k→Fin b→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (bp : ∀ t i,0<β t i) (bm : ∀ t,finSum (β t)=1)
    (room : ∀ j i,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (D t j i/(g t*α t i))≤C)
    (roomB : ∀ j i,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (D' t j i/(v t*β t i))≤C)
    (c L : R) (cp : 0<c) :
    let AA := fun t i=>Z t (A i)
    let BB := fun t i=>Z t (B i)
    let hw := fr.2.2.2.2.2.2.2.1
    let RA := fun t i=>orthogonalResidual (W t) (hw t) (AA t i)
    let RB := fun t i=>orthogonalResidual (W t) (hw t) (BB t i)
    (∀ i j,RealConverges (fun t=>coordinates (RA t) (D t i) j) (E i j)) →
    (∀ j,RealConverges (fun t=>u t*coordinates (RB t) (β t) j) (q j)) →
    (∀ i j,RealConverges (fun t=>coordinates (RB t) (D' t i) j) (F i j)) →
    (∀ j,RealConverges (fun t=>κ t*orthogonalResidual (W t) (hw t) (coordinates (AA t) (α t)) j) (-(c*q j))) →
    RealConverges (fun t=>κ t*u t*(K-dot (coordinates (AA t) (α t)) (coordinates (BB t) (β t)))) L →
    (∀ i,RealConverges (fun t=>s t/(g t*α t i)) 0) →
    (∀ i,RealConverges (fun t=>s t/(v t*β t i)) 0) →
    (∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (AA t) K i j*α t j/α t i) 0) →
    (∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (BB t) K i j*β t j/β t i) 0) →
    ∃ J : Nat,∃ θ : Nat→Fin (a+b)→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*
        zeroSelfDeficit (fun l=>Z (t+J) (Fin.addCases A B l)) K i j*θ t j/θ t i) 0) ∧
      let U := fun t=>orthogonalResidual (W (t+J)) (hw (t+J))
        (coordinates (fun j=>Z (t+J) (Fin.addCases A B j)) (θ t))
      ∀ t i,dot (Fin.cases q (joinVectors E F) i) (U t)=0 := by
  intro AA BB hw RA RB eL qL fL xL defic ar br ea eb
  obtain ⟨J,aa,bb,mu,ac,mp,mL,bc,ort,_⟩ := moving_double_history_retune E F q EInd RA RB
    α β D D' κ u g v κp up gp vp ap bp gap gapB room roomB eL fL c cp
    (fun j=>by simpa only [weighted_projection_residual_commute,RA] using xL j) qL
  let Sh := fun (a : Nat→R) (c : R) (P : RealConverges a c)=>convergence_after_common_tail a c P J
  let raw : Nat→Fin (a+b)→R := fun t=>Fin.addCases (aa t) (bb t)
  let total := fun t=>finSum (raw t)
  let lam := fun t=>(1:R)/total t
  let nu := fun t=>mu t/total t
  let old := fun t i=>aa t i/total t
  let fresh := fun t i=>bb t i/total t
  let θ : Nat→Fin (a+b)→R := fun t=>Fin.addCases (old t) (fresh t)
  have rawp t i : 0<raw t i := Fin.addCases (motive:=fun i=>0<raw t i)
    (fun i=>by simpa only [raw,Fin.addCases_left] using (ac t i).1)
    (fun i=>by simpa only [raw,Fin.addCases_right] using (bc t i).1) i
  have tp t : 0<total t := by
    have H := finite_sum_entry_le (raw t) (fun i=>le_of_lt (rawp t i)) (Fin.castAdd b i₀)
    have Z := rawp t (Fin.castAdd b i₀)
    change _≤total t at H
    grind only
  have lp t : 0<lam t := inverse_positive_of_positive _ (tp t)
  have np t : 0<nu t := (dual_positive_quantities_nonzero _ _ (mp t) (tp t)).2.2.2
  have ep t i : 0<old t i := (dual_positive_quantities_nonzero _ _ (ac t i).1 (tp t)).2.2.2
  have fp t i : 0<fresh t i := (dual_positive_quantities_nonzero _ _ (bc t i).1 (tp t)).2.2.2
  have scale x t : x/total t=lam t*x := by dsimp [lam];grind only
  have Eθ t : θ t=(fun i=>lam t*raw t i) := by
    funext i
    refine Fin.addCases (motive:=fun i=>θ t i=lam t*raw t i) ?_ ?_ i
    · intro j;simp only [θ,raw,Fin.addCases_left,old,scale]
    · intro j;simp only [θ,raw,Fin.addCases_right,fresh,scale]
  have θp t i : 0<θ t i := by rw [Eθ];exact mul_pos (lp t) (rawp t i)
  have θm t : finSum (θ t)=1 := by
    rw [Eθ,AwgnFieldProjection.finSum_scale]
    exact div_mul_cancel (a:=1) (show total t≠0 by have p:=tp t;grind only)
  have boxA t i : lam t*α (t+J) i≤2*old t i ∧ old t i≤2*(lam t*α (t+J) i) := by
    have H := mul_le_mul_of_nonneg_left (ac t i).2.1 (le_of_lt (lp t))
    have Q := mul_le_mul_of_nonneg_left (ac t i).2.2 (le_of_lt (lp t))
    rw [show old t i=lam t*aa t i from scale _ _]
    exact ⟨by grind only,by grind only⟩
  have boxB t i : nu t*β (t+J) i≤2*fresh t i ∧ fresh t i≤2*(nu t*β (t+J) i) := by
    have H := mul_le_mul_of_nonneg_left (bc t i).2.1 (le_of_lt (lp t))
    have Q := mul_le_mul_of_nonneg_left (bc t i).2.2 (le_of_lt (lp t))
    rw [show fresh t i=lam t*bb t i from scale _ _,show nu t=lam t*mu t from scale _ _]
    exact ⟨by grind only,by grind only⟩
  have ratio t : nu t/lam t=mu t := by
    have H := div_mul_cancel (a:=nu t) (show lam t≠0 by have p:=lp t;grind only)
    have J := div_mul_cancel (a:=(1:R)) (show lam t≠0 by have p:=lp t;grind only)
    have V := congrArg (fun x:R=>x*(1/lam t)) H
    have M : nu t=lam t*mu t := scale _ _
    grind only
  let src : Fin (a+b)→CentroidBlock m := Fin.addCases A B
  have Ag i : good (A i) := by simpa only [Fin.addCases_left] using sg (Fin.castAdd b i)
  have Bg i : good (B i) := by simpa only [Fin.addCases_right] using sg (Fin.natAdd a i)
  have ai : Function.Injective A := fun i j h=>Fin.ext (congrArg (fun k : Fin (a+b)=>k.val)
    (dist (show src (Fin.castAdd b i)=src (Fin.castAdd b j) by simp only [src,Fin.addCases_left,h])))
  have bi : Function.Injective B := by
    intro i j h
    have D := congrArg (fun k : Fin (a+b)=>k.val)
      (dist (show src (Fin.natAdd a i)=src (Fin.natAdd a j) by simp only [src,Fin.addCases_right,h]))
    change a+i.val=a+j.val at D
    exact Fin.ext (by omega)
  have ab i j : A i≠B j := by
    intro H
    have E := congrArg (fun k : Fin (a+b)=>k.val)
      (dist (show src (Fin.castAdd b i)=src (Fin.natAdd a j) by simp only [src,Fin.addCases_left,Fin.addCases_right,H]))
    change i.val=a+j.val at E
    have D:=i.isLt
    omega
  have cap := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ar' i := nested_fine_room_product s g κ (fun t=>α t i) gp κp (fun t=>ap t i) (ar i) gap
  have br' i := nested_fine_room_product s v u (fun t=>β t i) vp up (fun t=>bp t i) (br i) gapB
  have rt := retuned_merge_inherits_actual_entry_rates (fun t=>AA (t+J)) (fun t=>BB (t+J))
    (fun t=>α (t+J)) old (fun t=>β (t+J)) fresh (fun t=>s (t+J)) (fun t=>κ (t+J)) (fun t=>u (t+J))
    lam nu K c L cp (fun t=>κp _) (fun t=>up _) lp np (fun t=>ap _) (fun t=>bp _) ep fp (fun t=>am _) (fun t=>bm _)
    boxA boxB (fun t i j h=>cap _ _ _ (Ag i) (Ag j) (fun e=>h (ai e)))
    (fun t i j h=>cap _ _ _ (Bg i) (Bg j) (fun e=>h (bi e))) (fun t i j=>cap _ _ _ (Ag i) (Bg j) (ab i j))
    (fun i j=>Sh _ _ (ea i j)) (fun i j=>Sh _ _ (eb i j)) (fun i=>Sh _ _ (ar' i)) (fun i=>Sh _ _ (br' i))
    (by simpa only [ratio] using mL) (Sh _ _ defic)
  have ZE t : (fun i=>Z t (src i))=joinVectors (AA t) (BB t) := by
    funext i
    refine Fin.addCases (motive:=fun i=>Z t (src i)=joinVectors (AA t) (BB t) i) ?_ ?_ i <;> intros <;>
      simp only [src,joinVectors,Fin.addCases_left,Fin.addCases_right,AA,BB]
  let U := fun t=>orthogonalResidual (W (t+J)) (hw (t+J))
        (coordinates (fun j=>Z (t+J) (src j)) (θ t))
  have XU t : U t=(fun j=>lam t*(coordinates (RA (t+J)) (aa t) j+coordinates (RB (t+J)) (bb t) j)) := by
    have C : (fun i=>orthogonalResidual (W (t+J)) (hw (t+J)) (joinVectors (AA (t+J)) (BB (t+J)) i))=
        joinVectors (RA (t+J)) (RB (t+J)) := by
      funext i
      refine Fin.addCases (motive:=fun i=>orthogonalResidual (W (t+J)) (hw (t+J)) (joinVectors (AA (t+J)) (BB (t+J)) i)
            =joinVectors (RA (t+J)) (RB (t+J)) i) ?_ ?_ i <;> intros <;>
        simp only [RA,RB,joinVectors,Fin.addCases_left,Fin.addCases_right]
    dsimp only [U]
    rw [ZE,weighted_projection_residual_commute,C,Eθ,AwgnFieldProjection.coordinates_scale]
    change (fun j=>lam t*coordinates (joinVectors (RA (t+J)) (RB (t+J))) (Fin.addCases (aa t) (bb t)) j)=_
    rw [joined_atom_coordinates]
  refine ⟨J,θ,θp,θm,?_,?_⟩
  · intro i j
    have ZZ t : (fun i=>Z t (src i))=
      (fun i=>Fin.addCases (motive:=fun _ : Fin (a+b)=>Fin d→R) (AA t) (BB t) i) := ZE t
    change RealConverges (fun t=>s (t+J)*s (t+J)*zeroSelfDeficit (fun l=>Z (t+J) (src l)) K i j*θ t j/θ t i) 0
    simpa only [ZZ,θ] using rt i j
  · change ∀ t i,dot (Fin.cases q (joinVectors E F) i) (U t)=0
    intro t i
    change dot (Fin.cases q (joinVectors E F) i) (U t)=0
    rw [XU,dot_scale_right_real,ort,AwgnFieldToolkit.mul_zero]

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
