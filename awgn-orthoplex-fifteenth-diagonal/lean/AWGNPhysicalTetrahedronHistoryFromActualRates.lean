import AWGNRetuneWithTetrahedronCoverVanishing
import AWGNPhysicalPairedRetuneFromActualRates
import AWGNRetuneWithPairedCoverVanishing
import AWGNRegularReblendPriorRoom
import AWGNRecycledCalibrationRoom
import AWGNFourCoefficientSupport
import AWGNRetunedMergeInheritsActualRates
import AWGNMultistageRegularFullActivation
import AWGNWeightedRatesFromEitherNestedGauge

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_pos le_of_lt div_mul_cancel le_trans mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

set_option maxHeartbeats 29500000 in
theorem multistage_tetrahedron_history_retune_from_actual_rates {m n a h d : Nat}
    (W : Nat→Fin n→Fin d→R)
    (E : Fin h→Fin d→R) (q v w z : Fin d→R)
    (EInd : CoordinateIndependent E) (VI : CoordinateIndependent (tetrahedronHistoryBasis q v w z))
    (Eq : ∀ i,dot (E i) q=0) (Ev : ∀ i,dot (E i) v=0) (Ew : ∀ i,dot (E i) w=0) (Ez : ∀ i,dot (E i) z=0)
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin a→CentroidBlock m) (B : Fin 4→CentroidBlock m)
    (sg : ∀ i,good (Fin.addCases A B i))
    (dist : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) A B))
    (s κ g u I Jj Jk : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t) (gp : ∀ t,0<g t) (κp : ∀ t,0<κ t) (up : ∀ t,0<u t) (Ip : ∀ t,0<I t) (Jp : ∀ t,0<Jj t) (Jkp : ∀ t,0<Jk t)
    (gap : RealConverges (fun t=>g t/κ t) 0)
    (α : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R) (β : Nat→Fin 4→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (bp : ∀ t i,0<β t i) (bm : ∀ t,finSum (β t)=1)
    (room : ∀ j i,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (D t j i/(g t*α t i))≤C)
    (c L : R) (cp : 0<c) :
    let AA := fun t i=>Z t (A i)
    let BB := fun t i=>Z t (B i)
    let hw := fr.2.2.2.2.2.2.2.1
    let RA := fun t i=>orthogonalResidual (W t) (hw t) (AA t i)
    let RB := fun t i=>orthogonalResidual (W t) (hw t) (BB t i)
    (∀ i j,RealConverges (fun t=>coordinates (RA t) (D t i) j) (E i j)) →
    (∀ j,RealConverges (fun t=>u t*coordinates (RB t) (β t) j) (q j)) →
    (∀ j,RealConverges (fun t=>I t*RB t 1 j) (v j)) →
    (∀ j,RealConverges (fun t=>Jj t*RB t 2 j) (w j)) →
    (∀ j,RealConverges (fun t=>Jk t*RB t 3 j) (z j)) →
    (∀ j,RealConverges (fun t=>κ t*orthogonalResidual (W t) (hw t) (coordinates (AA t) (α t)) j) (-(c*q j))) →
    RealConverges (fun t=>κ t*u t*(K-dot (coordinates (AA t) (α t)) (coordinates (BB t) (β t)))) L →
    RealConverges (fun t=>I t/(u t*β t 1)) 0 →
    RealConverges (fun t=>Jj t/(u t*β t 2)) 0 →
    RealConverges (fun t=>Jk t/(u t*β t 3)) 0 →
    (∀ i,RealConverges (fun t=>s t/(g t*α t i)) 0) →
    (∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0) →
    (∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (AA t) K i j*α t j/α t i) 0) →
    (∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (BB t) K i j*β t j/β t i) 0) →
    ∃ J : Nat,∃ θ : Nat→Fin (a+4)→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*
        zeroSelfDeficit (fun l=>Z (t+J) (Fin.addCases A B l)) K i j*θ t j/θ t i) 0) ∧
      let U := fun t=>orthogonalResidual (W (t+J)) (hw (t+J))
        (coordinates (fun j=>Z (t+J) (Fin.addCases A B j)) (θ t))
      let V : Fin 4→Fin d→R := tetrahedronHistoryBasis q v w z
      (∀ t i,dot (joinVectors E V i) (U t)=0) ∧
      ∃ gh : Nat→R, ∃ Cal : Nat→Fin (h+4)→Fin (a+4)→R,
        (∀ t,0<gh t) ∧ (∀ j,RealConverges (fun t=>gh t*U t j) 0) ∧
        (∀ i,RealConverges (fun t=>s (t+J)/(gh t*θ t i)) 0) ∧
        (∀ i j,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (Cal t i j/(gh t*θ t j))≤M) ∧
        ∀ i j,RealConverges (fun t=>coordinates (fun l=>orthogonalResidual (W (t+J)) (hw (t+J))
          (Z (t+J) (Fin.addCases A B l))) (Cal t i) j) (joinVectors E V i j) := by
  intro AA BB hw RA RB eL qL vL wL zL xL defic fine fineW fineZ ar br ea eb
  obtain ⟨J,aa,bb,mu,ac,mp,mL,bc,eo,qo,vo,wo,zo,van⟩ := moving_retune_with_tetrahedron_cover_vanishing E q v w z EInd VI Eq Ev Ew Ez RA RB
    α D κ g u I Jj Jk β κp gp up Ip Jp Jkp ap bp eL qL vL wL zL c cp
    (fun j=>by simpa only [weighted_projection_residual_commute,RA] using xL j) fine fineW fineZ gap room
  let Sh := fun (a : Nat→R) (c : R) (P : RealConverges a c)=>convergence_after_common_tail a c P J
  let raw : Nat→Fin (a+4)→R := fun t=>Fin.addCases (aa t) (bb t)
  let total := fun t=>finSum (raw t)
  let lam := fun t=>(1:R)/total t
  let nu := fun t=>mu t/total t
  let old := fun t i=>aa t i/total t
  let fresh := fun t i=>bb t i/total t
  let θ : Nat→Fin (a+4)→R := fun t=>Fin.addCases (old t) (fresh t)
  have rawp t i : 0<raw t i := Fin.addCases (motive:=fun i=>0<raw t i)
    (fun i=>by simpa only [raw,Fin.addCases_left] using (ac t i).1)
    (fun i=>by simpa only [raw,Fin.addCases_right] using (bc t i).1) i
  have tp t : 0<total t := by
    have H := finite_sum_entry_le (raw t) (fun i=>le_of_lt (rawp t i)) (Fin.natAdd a (0:Fin 4))
    have Z := rawp t (Fin.natAdd a (0:Fin 4))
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
  let src : Fin (a+4)→CentroidBlock m := Fin.addCases A B
  have Ag i : good (A i) := by simpa only [Fin.addCases_left] using sg (Fin.castAdd 4 i)
  have Bg i : good (B i) := by simpa only [Fin.addCases_right] using sg (Fin.natAdd a i)
  have ai : Function.Injective A := fun i j h=>Fin.ext (congrArg (fun k : Fin (a+4)=>k.val)
    (dist (show src (Fin.castAdd 4 i)=src (Fin.castAdd 4 j) by simp only [src,Fin.addCases_left,h])))
  have bi : Function.Injective B := by
    intro i j h
    have D := congrArg (fun k : Fin (a+4)=>k.val)
      (dist (show src (Fin.natAdd a i)=src (Fin.natAdd a j) by simp only [src,Fin.addCases_right,h]))
    change a+i.val=a+j.val at D
    exact Fin.ext (by omega)
  have ab i j : A i≠B j := by
    intro H
    have E := congrArg (fun k : Fin (a+4)=>k.val)
      (dist (show src (Fin.castAdd 4 i)=src (Fin.natAdd a j) by simp only [src,Fin.addCases_left,Fin.addCases_right,H]))
    change i.val=a+j.val at E
    have D:=i.isLt
    omega
  have cap := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have ar' i := nested_fine_room_product s g κ (fun t=>α t i) gp κp (fun t=>ap t i) (ar i) gap
  have rt := retuned_merge_inherits_actual_entry_rates (fun t=>AA (t+J)) (fun t=>BB (t+J))
    (fun t=>α (t+J)) old (fun t=>β (t+J)) fresh (fun t=>s (t+J)) (fun t=>κ (t+J)) (fun t=>u (t+J))
    lam nu K c L cp (fun t=>κp _) (fun t=>up _) lp np (fun t=>ap _) (fun t=>bp _) ep fp (fun t=>am _) (fun t=>bm _)
    boxA boxB (fun t i j h=>cap _ _ _ (Ag i) (Ag j) (fun e=>h (ai e)))
    (fun t i j h=>cap _ _ _ (Bg i) (Bg j) (fun e=>h (bi e))) (fun t i j=>cap _ _ _ (Ag i) (Bg j) (ab i j))
    (fun i j=>Sh _ _ (ea i j)) (fun i j=>Sh _ _ (eb i j)) (fun i=>Sh _ _ (ar' i)) (fun i=>Sh _ _ (br i))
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
  let V : Fin 4→Fin d→R := tetrahedronHistoryBasis q v w z
  let gh := fun t=>κ (t+J)*total t
  have ghp t : 0<gh t := mul_pos (κp _) (tp t)
  have ge t i : gh t*θ t i=κ (t+J)*raw t i := by
    rw [Eθ]
    have H := div_mul_cancel (a:=(1:R)) (show total t≠0 by have p:=tp t;grind only)
    change lam t*total t=1 at H
    dsimp only [gh]
    grind only
  have van' j : RealConverges (fun t=>gh t*U t j) 0 := by
    have T t : gh t*U t j=κ (t+J)*(coordinates (RA (t+J)) (aa t) j+coordinates (RB (t+J)) (bb t) j) := by
      rw [XU]
      have H := div_mul_cancel (a:=(1:R)) (show total t≠0 by have p:=tp t;grind only)
      change lam t*total t=1 at H
      dsimp only [gh]
      grind only
    simpa only [T] using van j
  have Aone : RealConverges (fun t=>κ (t+J)*(1:R)/κ (t+J)) 1 := by
    have eq t : κ (t+J)*(1:R)/κ (t+J)=1 := by
      have H := div_mul_cancel (a:=κ (t+J)) (show κ (t+J)≠0 by have p:=κp (t+J);grind only)
      have C := div_mul_cancel (a:=(1:R)) (show κ (t+J)≠0 by have p:=κp (t+J);grind only)
      have Z := congrArg (fun x:R=>x*(1/κ (t+J))) H
      grind only
    simpa only [eq] using limit_const (1:R)
  have srA i : RealConverges (fun t=>s (t+J)/(κ (t+J)*aa t i)) 0 :=
    recycled_calibration_scaled_room (fun t=>s (t+J)) (fun t=>κ (t+J)) (fun _=>1) (fun t=>κ (t+J))
      (fun t=>α (t+J) i) (fun t=>aa t i) 1 (fun t=>le_of_lt (sp _)) (fun t=>κp _) (fun _=>by grind only)
      (fun t=>κp _) (fun t=>ap _ _) (fun t=>(ac t i).1)
      (fun t=>by simpa only [Lean.Grind.Semiring.one_mul] using (ac t i).2.1) (by grind only) Aone (Sh _ _ (ar' i))
  have srB i : RealConverges (fun t=>s (t+J)/(κ (t+J)*bb t i)) 0 :=
    recycled_calibration_scaled_room (fun t=>s (t+J)) (fun t=>κ (t+J)) mu (fun t=>u (t+J))
      (fun t=>β (t+J) i) (fun t=>bb t i) c (fun t=>le_of_lt (sp _)) (fun t=>κp _) mp (fun t=>up _) (fun t=>bp _ _)
      (fun t=>(bc t i).1) (fun t=>(bc t i).2.1) cp mL (Sh _ _ (br i))
  have sr i : RealConverges (fun t=>s (t+J)/(gh t*θ t i)) 0 := by
    simp only [ge]
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>s (t+J)/(κ (t+J)*raw t i)) 0) ?_ ?_ i
    · intro i;simpa only [raw,Fin.addCases_left] using srA i
    · intro i;simpa only [raw,Fin.addCases_right] using srB i
  let Bcal : Nat→Fin 4→Fin 4→R := fun t=>Fin.cases (fun i=>u (t+J)*β (t+J) i)
    (Fin.cases (fun i=>if i=1 then I (t+J) else 0) (Fin.cases (fun i=>if i=2 then Jj (t+J) else 0) (fun _ i=>if i=3 then Jk (t+J) else 0)))
  let Cal : Nat→Fin (h+4)→Fin (a+4)→R := fun t=>Fin.addCases
    (fun i=>Fin.addCases (D (t+J) i) (fun _ : Fin 4=>0))
    (fun i=>Fin.addCases (fun _ : Fin a=>0) (Bcal t i))
  have CRold i j : ∃ C:R,0≤C ∧ ∃ T,∀ t,T≤t→realAbs (D (t+J) i j/(κ (t+J)*aa t j))≤C :=
    regular_prior_pair_signed_room_compared (fun t=>D (t+J) i j) (fun t=>κ (t+J)) (fun t=>α (t+J) j)
      (fun t=>aa t j) (fun t=>κp _) (fun t=>ap _ _) (fun t=>(ac t j).1)
      (fun t=>(ac t j).2.1) (by
        obtain ⟨T,B⟩ := (many_atom_signed_room_refine D g κ α gp κp ap gap room i j).2
        exact ⟨2,by grind only,T,fun t ht=>B (t+J) (by omega)⟩)
  have absBound (x : Nat→R) (c : R) (L : RealConverges x c) :
      ∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (x t)≤M := by
    obtain ⟨M,Mp,N,H⟩ := eventual_bound _ _ L
    refine ⟨M,le_of_lt Mp,N,fun t ht=>?_⟩
    have L := H t ht
    unfold realAbs
    split <;> grind only
  have CRnew (X : Nat→R) j (P : R)
      (L : RealConverges (fun t=>X t/(u (t+J)*β (t+J) j)) P) :
      ∃ C:R,0≤C ∧ ∃ T,∀ t,T≤t→realAbs (X t/(κ (t+J)*bb t j))≤C := by
    apply regular_prior_pair_signed_room_compared X (fun t=>κ (t+J)) (fun t=>mu t*β (t+J) j) (fun t=>bb t j)
      (fun t=>κp _) (fun t=>mul_pos (mp t) (bp _ _)) (fun t=>(bc t j).1) (fun t=>(bc t j).2.1)
    -- Use the product u*β as the actual single denominator, whose
    -- calibrated ratio agrees with κ*μ/u after including β in the share.
    have ratio' t : κ (t+J)*(mu t*β (t+J) j)/(u (t+J)*β (t+J) j)=κ (t+J)*mu t/u (t+J) := by
      have P := mul_pos (up (t+J)) (bp (t+J) j)
      have A := div_mul_cancel (a:=κ (t+J)*(mu t*β (t+J) j)) (show u (t+J)*β (t+J) j≠0 by grind only)
      have B := div_mul_cancel (a:=κ (t+J)*mu t) (show u (t+J)≠0 by have H:=up (t+J);grind only)
      have C := div_mul_cancel (a:=(1:R)) (show u (t+J)*β (t+J) j≠0 by grind only)
      have eq : (κ (t+J)*(mu t*β (t+J) j)/(u (t+J)*β (t+J) j)-κ (t+J)*mu t/u (t+J))*
         (u (t+J)*β (t+J) j)=0 := by grind only
      have m := congrArg (fun x:R=>x*(1/(u (t+J)*β (t+J) j))) eq
      grind only
    exact absBound _ _ (recycled_calibration_singleton_room X (fun t=>κ (t+J)) (fun t=>mu t*β (t+J) j)
      (fun t=>u (t+J)*β (t+J) j) c P (fun t=>κp _) (fun t=>mul_pos (mp t) (bp _ _))
      (fun t=>mul_pos (up _) (bp _ _)) cp (by simpa only [ratio'] using mL) L)
  have CBmain j : ∃ C:R,0≤C ∧ ∃ T,∀ t,T≤t→realAbs ((u (t+J)*β (t+J) j)/(κ (t+J)*bb t j))≤C := by
    apply CRnew _ _ 1
    have eq t : (u (t+J)*β (t+J) j)/(u (t+J)*β (t+J) j)=1 := by
      let p := u (t+J)*β (t+J) j
      have pp : 0<p := mul_pos (up _) (bp _ _)
      have H := div_mul_cancel (a:=p) (show p≠0 by grind only)
      have C := div_mul_cancel (a:=(1:R)) (show p≠0 by grind only)
      have K := congrArg (fun x:R=>x*(1/p)) H
      change p/p=1
      grind only
    simpa only [eq] using limit_const (1:R)
  have zRoom i : ∃ C:R,0≤C ∧ ∃ T,∀ t,T≤t→realAbs ((0:R)/(κ (t+J)*raw t i))≤C := by
    refine ⟨0,AwgnFieldToolkit.le_refl,0,fun t _=>?_⟩
    rw [awgn_div_zero_num _ (mul_pos (κp _) (rawp t i))]
    unfold realAbs
    split <;> grind only
  have CR i j : ∃ C:R,0≤C ∧ ∃ T,∀ t,T≤t→realAbs (Cal t i j/(gh t*θ t j))≤C := by
    simp only [ge]
    refine Fin.addCases (motive:=fun i=>∃ C:R,0≤C ∧ ∃ T,∀ t,T≤t→realAbs (Cal t i j/(κ (t+J)*raw t j))≤C) ?_ ?_ i
    · intro i
      refine Fin.addCases (motive:=fun j=>∃ C:R,0≤C ∧ ∃ T,∀ t,T≤t→realAbs
        (Cal t (Fin.castAdd 4 i) j/(κ (t+J)*raw t j))≤C) ?_ ?_ j
      · intro j;simpa only [Cal,raw,Fin.addCases_left] using CRold i j
      · intro j;simpa only [Cal,Fin.addCases_left,Fin.addCases_right] using zRoom (Fin.natAdd a j)
    · intro i
      refine Fin.addCases (motive:=fun j=>∃ C:R,0≤C ∧ ∃ T,∀ t,T≤t→realAbs
        (Cal t (Fin.natAdd h i) j/(κ (t+J)*raw t j))≤C) ?_ ?_ j
      · intro j;simpa only [Cal,Fin.addCases_right,Fin.addCases_left] using zRoom (Fin.castAdd 4 j)
      · intro j
        have all : ∀ i : Fin 4,i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
        rcases all i with rfl|rfl|rfl|rfl
        · simpa only [Cal,Bcal,raw,Fin.addCases_right,Fin.cases_zero] using CBmain j
        · by_cases e : j=1
          · subst j;simpa only [Cal,Bcal,raw,Fin.addCases_right,show (1:Fin 4)=(0:Fin 3).succ from rfl,
              Fin.cases_succ,Fin.cases_zero,ite_true] using CRnew (fun t=>I (t+J)) 1 0 (Sh _ _ fine)
          · have en : j≠(0:Fin 3).succ := e
            simpa only [Cal,Bcal,Fin.addCases_right,show (1:Fin 4)=(0:Fin 3).succ from rfl,
              Fin.cases_succ,Fin.cases_zero,en,ite_false] using zRoom (Fin.natAdd a j)
        · by_cases e : j=2
          · subst j;simpa only [Cal,Bcal,raw,Fin.addCases_right,show (2:Fin 4)=(1:Fin 3).succ from rfl,
              show (1:Fin 3)=(0:Fin 2).succ from rfl,Fin.cases_succ,Fin.cases_zero,ite_true] using CRnew (fun t=>Jj (t+J)) 2 0 (Sh _ _ fineW)
          · have en : j≠(0:Fin 2).succ.succ := e
            simpa only [Cal,Bcal,Fin.addCases_right,show (2:Fin 4)=(1:Fin 3).succ from rfl,
              show (1:Fin 3)=(0:Fin 2).succ from rfl,Fin.cases_succ,Fin.cases_zero,en,ite_false] using zRoom (Fin.natAdd a j)
        · by_cases e : j=3
          · subst j;simpa only [Cal,Bcal,raw,Fin.addCases_right,show (3:Fin 4)=(2:Fin 3).succ from rfl,
              show (2:Fin 3)=(1:Fin 2).succ from rfl,show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ,Fin.cases_zero,ite_true] using CRnew (fun t=>Jk (t+J)) 3 0 (Sh _ _ fineZ)
          · have en : j≠(0:Fin 1).succ.succ.succ := e
            simpa only [Cal,Bcal,Fin.addCases_right,show (3:Fin 4)=(2:Fin 3).succ from rfl,
              show (2:Fin 3)=(1:Fin 2).succ from rfl,show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ,Fin.cases_zero,en,ite_false] using zRoom (Fin.natAdd a j)
  let RR := fun t i=>orthogonalResidual (W (t+J)) (hw (t+J)) (Z (t+J) (src i))
  have CL i j : RealConverges (fun t=>coordinates (RR t) (Cal t i) j) (joinVectors E V i j) := by
    have AE t u : RR t (Fin.castAdd 4 u)=RA (t+J) u := by simp only [RR,src,Fin.addCases_left,RA,AA]
    have BE t u : RR t (Fin.natAdd a u)=RB (t+J) u := by simp only [RR,src,Fin.addCases_right,RB,BB]
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>coordinates (RR t) (Cal t i) j) (joinVectors E V i j)) ?_ ?_ i
    · intro i
      have L t : coordinates (RR t) (Cal t (Fin.castAdd 4 i)) j=coordinates (RA (t+J)) (D (t+J) i) j := by
        unfold coordinates
        rw [AwgnFieldProjection.finSum_partition (m:=a) (k:=4)]
        simp only [Cal,Fin.addCases_left,Fin.addCases_right,AE,AwgnFieldToolkit.zero_mul,
          AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
      simpa only [L,joinVectors,Fin.addCases_left] using Sh _ _ (eL i j)
    · intro i
      have L t : coordinates (RR t) (Cal t (Fin.natAdd h i)) j=coordinates (RB (t+J)) (Bcal t i) j := by
        unfold coordinates
        rw [AwgnFieldProjection.finSum_partition (m:=a) (k:=4)]
        simp only [Cal,Fin.addCases_left,Fin.addCases_right,BE,AwgnFieldToolkit.zero_mul,
          AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
      simp only [L,joinVectors,Fin.addCases_right]
      have all : ∀ i : Fin 4,i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
      rcases all i with rfl|rfl|rfl|rfl
      · have L0 t : coordinates (RB (t+J)) (Bcal t 0) j=u (t+J)*coordinates (RB (t+J)) (β (t+J)) j := by
          unfold coordinates
          rw [←AwgnFieldProjection.finSum_scale]
          congr 1
          funext i
          dsimp [Bcal]
          grind only
        simpa only [L0,V,tetrahedronHistoryBasis,Fin.cases_zero] using Sh _ _ (qL j)
      · change RealConverges (fun t=>coordinates (RB (t+J)) (Bcal t 1) j) (v j)
        have eq t : coordinates (RB (t+J)) (Bcal t 1) j=I (t+J)*RB (t+J) 1 j := by
          have rr : Bcal t 1=(fun l=>if l=(1:Fin 4) then I (t+J) else 0) := rfl
          rw [rr]
          unfold coordinates
          have eq' : (fun l=> (if l=(1:Fin 4) then I (t+J) else 0)*RB (t+J) l j)=
              (fun l=>if l=(1:Fin 4) then I (t+J)*RB (t+J) 1 j else 0) := by
            funext l
            by_cases h:l=(1:Fin 4)
            · subst l;simp only [ite_true]
            · simp only [h,ite_false,AwgnFieldToolkit.zero_mul]
          rw [eq',AwgnFieldProjection.finSum_single (fun _=>_)]
        simpa only [eq] using Sh _ _ (vL j)
      · change RealConverges (fun t=>coordinates (RB (t+J)) (Bcal t 2) j) (w j)
        have eq t : coordinates (RB (t+J)) (Bcal t 2) j=Jj (t+J)*RB (t+J) 2 j := by
          have rr : Bcal t 2=(fun l=>if l=(2:Fin 4) then Jj (t+J) else 0) := rfl
          rw [rr]
          unfold coordinates
          have eq' : (fun l=> (if l=(2:Fin 4) then Jj (t+J) else 0)*RB (t+J) l j)=
              (fun l=>if l=(2:Fin 4) then Jj (t+J)*RB (t+J) 2 j else 0) := by
            funext l
            by_cases h:l=(2:Fin 4)
            · subst l;simp only [ite_true]
            · simp only [h,ite_false,AwgnFieldToolkit.zero_mul]
          rw [eq',AwgnFieldProjection.finSum_single (fun _=>_)]
        simpa only [eq] using Sh _ _ (wL j)
      · change RealConverges (fun t=>coordinates (RB (t+J)) (Bcal t 3) j) (z j)
        have eq t : coordinates (RB (t+J)) (Bcal t 3) j=Jk (t+J)*RB (t+J) 3 j := by
          have rr : Bcal t 3=(fun l=>if l=(3:Fin 4) then Jk (t+J) else 0) := rfl
          rw [rr]
          unfold coordinates
          have eq' : (fun l=> (if l=(3:Fin 4) then Jk (t+J) else 0)*RB (t+J) l j)=
              (fun l=>if l=(3:Fin 4) then Jk (t+J)*RB (t+J) 3 j else 0) := by
            funext l
            by_cases h:l=(3:Fin 4)
            · subst l;simp only [ite_true]
            · simp only [h,ite_false,AwgnFieldToolkit.zero_mul]
          rw [eq',AwgnFieldProjection.finSum_single (fun _=>_)]
        simpa only [eq] using Sh _ _ (zL j)
  refine ⟨J,θ,θp,θm,?_,?_,gh,Cal,ghp,van',sr,CR,CL⟩
  · intro i j
    have ZZ t : (fun i=>Z t (src i))=
      (fun i=>Fin.addCases (motive:=fun _ : Fin (a+4)=>Fin d→R) (AA t) (BB t) i) := ZE t
    change RealConverges (fun t=>s (t+J)*s (t+J)*zeroSelfDeficit (fun l=>Z (t+J) (src l)) K i j*θ t j/θ t i) 0
    simpa only [ZZ,θ] using rt i j
  · intro t i
    change dot (joinVectors E V i) (U t)=0
    rw [XU,dot_scale_right_real]
    have E' : dot (joinVectors E V i) (fun j=>coordinates (RA (t+J)) (aa t) j+coordinates (RB (t+J)) (bb t) j)=0 := by
      refine Fin.addCases (motive:=fun i=>dot (joinVectors E V i) _=0) ?_ ?_ i
      · intro i;simpa only [joinVectors,Fin.addCases_left] using eo t i
      · intro i
        simp only [joinVectors,Fin.addCases_right]
        have all : ∀ i : Fin 4,i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
        rcases all i with rfl|rfl|rfl|rfl
        · exact qo t
        · exact vo t
        · exact wo t
        · exact zo t
    rw [E',AwgnFieldToolkit.mul_zero]

set_option maxHeartbeats 29500000 in
theorem multistage_card_four_history_retune_from_actual_rates {m n a h d b : Nat}
    (hb : b=4) (one two three : Fin b) (oneval : one.val=1) (twoval : two.val=2) (threeval : three.val=3)
    (W : Nat→Fin n→Fin d→R)
    (E : Fin h→Fin d→R) (q v w z : Fin d→R)
    (EInd : CoordinateIndependent E) (VI : CoordinateIndependent (tetrahedronHistoryBasis q v w z))
    (Eq : ∀ i,dot (E i) q=0) (Ev : ∀ i,dot (E i) v=0) (Ew : ∀ i,dot (E i) w=0) (Ez : ∀ i,dot (E i) z=0)
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m)
    (sg : ∀ i,good (Fin.addCases A B i))
    (dist : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) A B))
    (s κ g u I Jj Jk : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (sp : ∀ t,0<s t) (gp : ∀ t,0<g t) (κp : ∀ t,0<κ t) (up : ∀ t,0<u t) (Ip : ∀ t,0<I t) (Jp : ∀ t,0<Jj t) (Jkp : ∀ t,0<Jk t)
    (gap : RealConverges (fun t=>g t/κ t) 0)
    (α : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R) (β : Nat→Fin b→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (bp : ∀ t i,0<β t i) (bm : ∀ t,finSum (β t)=1)
    (room : ∀ j i,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (D t j i/(g t*α t i))≤C)
    (c L : R) (cp : 0<c) :
    let AA := fun t i=>Z t (A i)
    let BB := fun t i=>Z t (B i)
    let hw := fr.2.2.2.2.2.2.2.1
    let RA := fun t i=>orthogonalResidual (W t) (hw t) (AA t i)
    let RB := fun t i=>orthogonalResidual (W t) (hw t) (BB t i)
    (∀ i j,RealConverges (fun t=>coordinates (RA t) (D t i) j) (E i j)) →
    (∀ j,RealConverges (fun t=>u t*coordinates (RB t) (β t) j) (q j)) →
    (∀ j,RealConverges (fun t=>I t*RB t one j) (v j)) →
    (∀ j,RealConverges (fun t=>Jj t*RB t two j) (w j)) →
    (∀ j,RealConverges (fun t=>Jk t*RB t three j) (z j)) →
    (∀ j,RealConverges (fun t=>κ t*orthogonalResidual (W t) (hw t) (coordinates (AA t) (α t)) j) (-(c*q j))) →
    RealConverges (fun t=>κ t*u t*(K-dot (coordinates (AA t) (α t)) (coordinates (BB t) (β t)))) L →
    RealConverges (fun t=>I t/(u t*β t one)) 0 →
    RealConverges (fun t=>Jj t/(u t*β t two)) 0 →
    RealConverges (fun t=>Jk t/(u t*β t three)) 0 →
    (∀ i,RealConverges (fun t=>s t/(g t*α t i)) 0) →
    (∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0) →
    (∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (AA t) K i j*α t j/α t i) 0) →
    (∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (BB t) K i j*β t j/β t i) 0) →
    ∃ J : Nat,∃ θ : Nat→Fin (a+b)→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*
        zeroSelfDeficit (fun l=>Z (t+J) (Fin.addCases A B l)) K i j*θ t j/θ t i) 0) ∧
      let U := fun t=>orthogonalResidual (W (t+J)) (hw (t+J))
        (coordinates (fun j=>Z (t+J) (Fin.addCases A B j)) (θ t))
      let V : Fin 4→Fin d→R := tetrahedronHistoryBasis q v w z
      (∀ t i,dot (joinVectors E V i) (U t)=0) ∧
      ∃ gh : Nat→R, ∃ Cal : Nat→Fin (h+4)→Fin (a+b)→R,
        (∀ t,0<gh t) ∧ (∀ j,RealConverges (fun t=>gh t*U t j) 0) ∧
        (∀ i,RealConverges (fun t=>s (t+J)/(gh t*θ t i)) 0) ∧
        (∀ i j,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (Cal t i j/(gh t*θ t j))≤M) ∧
        ∀ i j,RealConverges (fun t=>coordinates (fun l=>orthogonalResidual (W (t+J)) (hw (t+J))
          (Z (t+J) (Fin.addCases A B l))) (Cal t i) j) (joinVectors E V i j) := by
  subst b
  have o1 : one=(1:Fin 4) := Fin.ext oneval
  have o2 : two=(2:Fin 4) := Fin.ext twoval
  have o3 : three=(3:Fin 4) := Fin.ext threeval
  subst three
  subst one
  subst two
  exact multistage_tetrahedron_history_retune_from_actual_rates W E q v w z EInd VI Eq Ev Ew Ez Z o good A B sg dist
    s κ g u I Jj Jk K H Q S G fr sp gp κp up Ip Jp Jkp gap α D β ap am bp bm room c L cp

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
