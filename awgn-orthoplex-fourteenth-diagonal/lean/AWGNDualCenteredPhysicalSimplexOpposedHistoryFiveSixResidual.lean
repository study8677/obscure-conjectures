import AWGNOpposedBlendNestedGauge
import AWGNSimplexFamilyMergedTargetEdgesFiveSixResidual
import AWGNPhysicalCenteredSimplexPacketFive
import AWGNDualSimplexConvexBalanceRecycled
import AWGNRecycledCalibrationRoom

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

private theorem macro_basis_entry_boundSixResidual (u b g m a B : R)
    (hu : 0<u) (hb : 0<b) (hg : 0<g) (hm : 0<m) (ha : 0<a)
    (cmp : m*b≤2*a) (bnd : 1/(g*m/u)≤B) :
    realAbs (u*b/(g*a))≤2*B := by
  have PG := AwgnFieldToolkit.mul_pos hg ha
  have Z := (dual_positive_quantities_nonzero _ _ (AwgnFieldToolkit.mul_pos hg hm) hu).2.2.2
  have I := inverse_positive_of_positive _ Z
  have R1 := AwgnFieldToolkit.div_mul_cancel (a:=g*m) (show u≠0 by grind only)
  have R2 := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show g*m/u≠0 by grind only)
  have UU : (g*m)*(1/(g*m/u))=u := by
    have H := congrArg (fun z:R=>z*(1/(g*m/u))) R1
    grind only
  have r := AwgnFieldToolkit.mul_le_mul_of_nonneg_left cmp (le_of_lt hg)
  have s := AwgnFieldToolkit.mul_le_mul_of_nonneg_right r (le_of_lt I)
  have h : u*b≤(2*(g*a))*(1/(g*m/u)) := by
    have L : (g*(m*b))*(1/(g*m/u))=u*b := by grind only
    rw [L] at s
    have E : g*(2*a)=2*(g*a) := by grind only
    rwa [E] at s
  have U := AwgnFieldToolkit.mul_le_mul_of_nonneg_left bnd (le_of_lt (AwgnFieldToolkit.mul_pos (show (0:R)<2 by grind only) PG))
  have H := AwgnFieldToolkit.le_trans h U
  have T := AwgnFieldToolkit.div_mul_cancel (a:=u*b) (show g*a≠0 by grind only)
  have P := (dual_positive_quantities_nonzero _ _ (AwgnFieldToolkit.mul_pos hu hb) PG).2.2.2
  unfold realAbs
  split <;> try grind only
  apply positive_scale_le_cancel PG
  calc
    (g*a)*(u*b/(g*a)) = u*b := by grind only
    _ ≤ (2*(g*a))*B := H
    _ = (g*a)*(2*B) := by grind only

set_option maxHeartbeats 17000000 in
theorem dual_centered_physical_simplex_opposed_history_fiveSixResidual {m n a b : Nat}
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R)
    (_WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (B : Fin (b+1)→CentroidBlock m)
    (ag : ∀ i,good (A i)) (bg : ∀ i,good (B i))
    (AB : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) A B))
    (v : CentroidBlock m→Fin (n+6)→R)
    (pa : SimplexCompactCovering W W0 Z o good A s K S v id)
    (pb : SimplexCompactCovering W W0 Z o good B s K S v id)
    (RA : CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v pa)
    (RB : CenteredSimplexPhysicalRates W W0 Z o good B s K H Q S G fr v pb)
    (r₀ : R) (r₀p : 0<r₀) (opp : ∀ j,pa.val j + r₀*pb.val j=0)
    (wa0 : pa.weight=0) (wb0 : pb.weight=0) :
    let E : Fin ((a+b)+1)→Fin (n+6)→R := Fin.cases pb.val
      (Fin.addCases (fun i : Fin a=>v (A i.succ)) (fun i : Fin b=>v (B i.succ)))
    CoordinateIndependent E →
    let _inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    let sites := Fin.addCases (motive:=fun _=>CentroidBlock m) A B
    ∃ J : Nat,∃ θ : Nat→Fin ((a+1)+(b+1))→R,∃ g : Nat→R,∃ D : Nat→Fin ((a+b)+1)→Fin ((a+1)+(b+1))→R,
      (∀ t,0<g t) ∧ (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*zeroSelfDeficit (fun l=>Z (t+J) (sites l)) K i j*θ t j/θ t i) 0) ∧
      (∀ t i,dot (E i) (orthogonalResidual (W (t+J)) (fr.2.2.2.2.2.2.2.1 (t+J))
        (coordinates (fun j=>Z (t+J) (sites j)) (θ t)))=0) ∧
      (∀ j,RealConverges (fun t=>g t*orthogonalResidual (W (t+J)) (fr.2.2.2.2.2.2.2.1 (t+J))
        (coordinates (fun i=>Z (t+J) (sites i)) (θ t)) j) 0) ∧
      (∀ i,RealConverges (fun t=>s (t+J)/(g t*θ t i)) 0) ∧
      (∀ i j,i≠j→(NestedPairCoarseGauges (fun t=>s (t+J)) (fun t=>θ t i) (fun t=>θ t j)
        (fun t=>centroidRawProfile (Z (t+J) (sites i))) (fun t=>centroidRawProfile (Z (t+J) (sites j)))) ∨
        (NestedDirectedSharpGauges (fun t=>s (t+J)) (fun t=>θ t i) (fun t=>θ t j)
          (fun t=>K-dot (Z (t+J) (sites i)) (Z (t+J) (sites j))))) ∧
      (∀ i j,∃ B:R,0≤B ∧ ∃ N,∀ t,N≤t→realAbs (D t i j/(g t*θ t j))≤B) ∧
      (∀ i j,RealConverges (fun t=>coordinates (fun l=>orthogonalResidual (W (t+J)) (fr.2.2.2.2.2.2.2.1 (t+J))
        (Z (t+J) (sites l))) (D t i) j) (E i j)) := by
  intro E ind inv sites
  let U := fun t=>coordinates (fun i=>Z t (A i)) (pa.α t)
  let V := fun t=>coordinates (fun i=>Z t (B i)) (pb.α t)
  let P := fun t=>orthogonalResidual (fun i=>W t (pa.p i)) (pa.h t) (U t)
  let Pr := fun t=>orthogonalResidual (fun i=>W t (pb.p i)) (pb.h t) (V t)
  let w := RA.w
  let u := RB.w
  let hw := fr.2.2.2.2.2.2.2.1
  have wp := RA.wp
  have up := RB.wp
  let A₂ := fun t i=>orthogonalResidual (W t) (hw t) (Z t (A i))
  let B₂ := fun t i=>orthogonalResidual (W t) (hw t) (Z t (B i))
  obtain ⟨J,θ,γ,lam,mu,mix,ratio,mass,cmpA,cmpB,bal,van⟩ := dual_simplex_convex_balance_recycled A₂ B₂
    pa.α (fun t i=>inv t (A i)) pb.α (fun t i=>inv t (B i)) pa.ap pb.ap pa.am pb.am w u wp up
    (fun i=>v (A i)) (fun i=>v (B i)) pa.val pb.val r₀ r₀p opp ind
    RA.coarse RB.coarse RA.fine RB.fine RA.rawScaledL RB.rawScaledL RA.macroL RB.macroL
  let Aall : Fin ((a+1)+(b+1))→CentroidBlock m := fun i=>Fin.addCases (motive:=fun _=>CentroidBlock m) A B i
  let wt : Nat→Fin ((a+1)+(b+1))→R := fun t i=>Fin.addCases (motive:=fun _=>R) (θ t) (γ t) i
  let η := fun t=>t+J
  have es : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let LL := fun (Y : Nat→R) (c : R) (h : RealConverges Y c)=>limit_along_strict_steps Y c h η es
  have ba i j : B i≠A j := by
    intro h
    have V := AB (show Aall (Fin.natAdd (a+1) i)=Aall (Fin.castAdd (b+1) j) by
      simpa only [Aall,Fin.addCases_right,Fin.addCases_left])
    have H := congrArg (fun i : Fin ((a+1)+(b+1))=>i.val) V
    change a+1+i.val=j.val at H
    have _ := j.isLt
    omega
  have rel := covering_simplex_relative_cross pa pb bg ba (fun t=>le_of_lt (sp t))
  have Adot : ∀ j,RealConverges (fun t=>w t*P t j) (pa.val j) := RA.ownMacroL
  have Bdot : ∀ j,RealConverges (fun t=>u t*Pr t j) (pb.val j) := RB.ownMacroL
  have deficit := nested_fine_macro_deficit_limit U V P Pr w u K pa.val pb.val
    (fun t=>le_of_lt (wp t)) (fun t=>le_of_lt (up t))
    (wa0 ▸ RA.wl) (wb0 ▸ RB.wl) Adot Bdot rel
  have ia : Function.Injective A := fun i j h=>Fin.ext
    (congrArg (fun i : Fin ((a+1)+(b+1))=>i.val) (AB
      (show Aall (Fin.castAdd (b+1) i)=Aall (Fin.castAdd (b+1) j) by simpa only [Aall,Fin.addCases_left])))
  have ib : Function.Injective B := by
    intro i j h
    have Hz := AB (show Aall (Fin.natAdd (a+1) i)=Aall (Fin.natAdd (a+1) j) by
      simpa only [Aall,Fin.addCases_right])
    have H := congrArg (fun i : Fin ((a+1)+(b+1))=>i.val) Hz
    change a+1+i.val=a+1+j.val at H
    exact Fin.ext (by omega)
  have cap := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have rate := balanced_pair_merge_entry_rates (fun t i=>Z (η t) (A i)) (fun t i=>Z (η t) (B i))
    (fun t=>pa.α (η t)) θ (fun t=>pb.α (η t)) γ (fun t=>s (η t)) (fun t=>w (η t)) (fun t=>u (η t)) lam mu
    (fun t=>pa.major (η t)) (fun t=>pb.major (η t)) K r₀ (-(dot pa.val pb.val)) K0 r₀p
    (fun t=>wp _) (fun t=>up _) (fun t=>(mix t).1) (fun t=>(mix t).2.1)
    (fun t=>pa.ap _) (fun t=>pb.ap _) (fun t i=>(cmpA t i).1) (fun t i=>(cmpB t i).1)
    (fun t=>pa.am _) (fun t=>pb.am _) (fun t i=>(cmpA t i).2) (fun t i=>(cmpB t i).2)
    (fun t=>pa.major0 _) (fun t=>pb.major0 _) (fun t=>pa.majorN _) (fun t=>pb.majorN _)
    (fun t i j ne=>cap _ _ _ (ag i) (ag j) (fun h=>ne (ia h)))
    (fun t i j ne=>cap _ _ _ (bg i) (bg j) (fun h=>ne (ib h)))
    (fun t i j=>cap _ _ _ (ag i) (bg j) (Ne.symm (ba j i)))
    (LL _ _ pa.majorL) (LL _ _ pb.majorL) (fun i=>LL _ _ (RA.scaleRoom i)) (fun i=>LL _ _ (RB.scaleRoom i)) ratio
    (LL _ _ deficit)
  have Ueq t : coordinates (fun i=>Z (η t) (Aall i)) (wt t)=
      (fun j=>coordinates (fun i=>Z (η t) (A i)) (θ t) j+coordinates (fun i=>Z (η t) (B i)) (γ t) j) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_partition (m:=a+1) (k:=b+1)]
    simp only [wt,Aall,Fin.addCases_left,Fin.addCases_right]
  have roweq t : (fun i=>Z (η t) (Aall i))=Fin.addCases (motive:=fun _=>Fin (n+6)→R)
      (fun i=>Z (η t) (A i)) (fun i=>Z (η t) (B i)) := by
    funext i
    refine Fin.addCases (motive:=fun i=>Z (η t) (Aall i)=Fin.addCases (motive:=fun _=>Fin (n+6)→R)
      (fun i=>Z (η t) (A i)) (fun i=>Z (η t) (B i)) i) ?_ ?_ i
    · intro i;simp only [Aall,Fin.addCases_left]
    · intro i;simp only [Aall,Fin.addCases_right]
  have Wp t i : 0<wt t i :=
    Fin.addCases (m:=a+1) (n:=b+1) (motive:=fun i=>0<wt t i) (fun a=>by simpa only [wt,Fin.addCases_left] using (cmpA t a).1)
      (fun b=>by simpa only [wt,Fin.addCases_right] using (cmpB t b).1) i
  have Wm t : finSum (wt t)=1 := by
    rw [AwgnFieldProjection.finSum_partition (m:=a+1) (k:=b+1)]
    simp only [wt,Fin.addCases_left,Fin.addCases_right,(mass t).1,(mass t).2,(mix t).2.2]
  have probe t i : dot (E i) (orthogonalResidual (W (η t)) (hw (η t))
      (coordinates (fun i=>Z (η t) (Aall i)) (wt t)))=0 := by
    rw [Ueq,orthogonal_residual_add_vectors,weighted_projection_residual_commute,weighted_projection_residual_commute]
    exact bal t i

  let g := fun t=>w (η t)/lam t
  have gp t : 0<g t := (dual_positive_quantities_nonzero _ _ (wp _) (mix t).1).2.2.2
  have G t : g t*lam t=w (η t) := AwgnFieldToolkit.div_mul_cancel (show lam t≠0 by have H:=(mix t).1;grind only)
  have GA : RealConverges (fun t=>g t*lam t/w (η t)) 1 := by
    have E t : g t*lam t/w (η t)=1 := by
      rw [G];have J := AwgnFieldToolkit.div_mul_cancel (a:=w (η t)) (show w (η t)≠0 by have H:=wp (η t);grind only);have H := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show w (η t)≠0 by have H:=wp (η t);grind only);grind only
    simpa only [E] using limit_const (1:R)
  have GB : RealConverges (fun t=>g t*mu t/u (η t)) r₀ := by
    have E t : g t*mu t/u (η t)=w (η t)*(mu t/lam t)/u (η t) := by
      congr 1
      have Q := AwgnFieldToolkit.div_mul_cancel (a:=mu t) (show lam t≠0 by have H:=(mix t).1;grind only)
      have L := G t
      grind only
    simpa only [E] using ratio
  have shrinkA (X : Nat→R) (X0 : ∀ t,0≤X t) i (L : RealConverges (fun t=>X t/(w (η t)*pa.α (η t) i)) 0) :
      RealConverges (fun t=>X t/(g t*θ t i)) 0 :=
    recycled_calibration_scaled_room X g lam (fun t=>w (η t)) (fun t=>pa.α (η t) i) (fun t=>θ t i) 1 X0 gp
      (fun t=>(mix t).1) (fun t=>wp _) (fun t=>pa.ap _ i) (fun t=>(cmpA t i).1)
      (fun t=>(cmpA t i).2.1) (by grind only) GA L
  have shrinkB (X : Nat→R) (X0 : ∀ t,0≤X t) i (L : RealConverges (fun t=>X t/(u (η t)*pb.α (η t) i)) 0) :
      RealConverges (fun t=>X t/(g t*γ t i)) 0 :=
    recycled_calibration_scaled_room X g mu (fun t=>u (η t)) (fun t=>pb.α (η t) i) (fun t=>γ t i) r₀ X0 gp
      (fun t=>(mix t).2.1) (fun t=>up _) (fun t=>pb.ap _ i) (fun t=>(cmpB t i).1)
      (fun t=>(cmpB t i).2.1) r₀p GB L
  have small j : RealConverges (fun t=>g t*orthogonalResidual (W (η t)) (hw (η t))
      (coordinates (fun i=>Z (η t) (Aall i)) (wt t)) j) 0 := by
    simpa only [g,Ueq,orthogonal_residual_add_vectors,weighted_projection_residual_commute,A₂,B₂] using van j
  have sr i : RealConverges (fun t=>s (η t)/(g t*wt t i)) 0 :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>s (η t)/(g t*wt t i)) 0)
      (fun i=>by simpa only [wt,Fin.addCases_left] using shrinkA (fun t=>s (η t)) (fun t=>le_of_lt (sp _)) i (LL _ _ (RA.scaleRoom i)))
      (fun i=>by simpa only [wt,Fin.addCases_right] using shrinkB (fun t=>s (η t)) (fun t=>le_of_lt (sp _)) i (LL _ _ (RB.scaleRoom i))) i
  let X := fun t i=>orthogonalResidual (W (η t)) (hw (η t)) (Z (η t) (Aall i))
  let pick : Fin (a+b)→Fin ((a+1)+(b+1)) := Fin.addCases (fun i : Fin a=>Fin.castAdd (b+1) i.succ) (fun i : Fin b=>Fin.natAdd (a+1) i.succ)
  let basis : Nat→Fin ((a+b)+1)→Fin ((a+1)+(b+1))→R := fun t=>Fin.cases
    (Fin.addCases (motive:=fun _=>R) (fun _ : Fin (a+1)=>0) (fun i=>u (η t)*pb.α (η t) i))
    (fun i j=>if j=pick i then inv (η t) (Aall j) else 0)
  have rawL i j : RealConverges (fun t=>inv (η t) (Aall i)*X t i j) (v (Aall i) j) :=
    Fin.addCases (motive:=fun i=>RealConverges (fun t=>inv (η t) (Aall i)*X t i j) (v (Aall i) j))
      (fun i=>by simpa only [Aall,X,Fin.addCases_left] using LL _ _ (RA.rawScaledL i j))
      (fun i=>by simpa only [Aall,X,Fin.addCases_right] using LL _ _ (RB.rawScaledL i j)) i
  have one i : v (Aall (pick i))=E i.succ :=
    Fin.addCases (motive:=fun i=>v (Aall (pick i))=E i.succ)
      (fun i=>by simp only [Aall,pick,E,Fin.cases_succ,Fin.addCases_left])
      (fun i=>by simp only [Aall,pick,E,Fin.cases_succ,Fin.addCases_right]) i
  have rawBasis i j : RealConverges (fun t=>coordinates (X t) (basis t i) j) (E i j) := by
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>coordinates (X t) (basis t i) j) (E i j)) ?_ ?_ i
    · have eq t : coordinates (X t) (basis t 0) j=u (η t)*coordinates (B₂ (η t)) (pb.α (η t)) j := by
        unfold coordinates
        rw [AwgnFieldProjection.finSum_partition (m:=a+1) (k:=b+1)]
        simp only [basis,Fin.cases_zero,Fin.addCases_left,Fin.addCases_right,AwgnFieldToolkit.zero_mul,
          AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add,X,Aall,B₂]
        rw [←AwgnFieldProjection.finSum_scale]; congr 1;funext i;grind only
      simpa only [eq,E,Fin.cases_zero] using LL _ _ (RB.macroL j)
    · intro i
      have eq t : coordinates (X t) (basis t i.succ) j=inv (η t) (Aall (pick i))*X t (pick i) j := by
        unfold coordinates
        have eq' : (fun l=>basis t i.succ l*X t l j)=(fun l=>if l=pick i then inv (η t) (Aall l)*X t l j else 0) := by
          funext l;dsimp [basis];split <;> grind only
        rw [eq',AwgnFieldProjection.finSum_single]
      simpa only [eq,one] using rawL (pick i) j
  have aRoom i : RealConverges (fun t=>inv (η t) (Aall i)/(g t*wt t i)) 0 := by
    refine Fin.addCases (m:=a+1) (n:=b+1) (motive:=fun i=>RealConverges (fun t=>inv (η t) (Aall i)/(g t*wt t i)) 0) ?_ ?_ i
    · intro j
      have Q := shrinkA (fun t=>inv (η t) (A j))
        (fun t=>le_of_lt (compact_weight_positive (fun _ : Fin 1=>Z (η t) (A j)) 0)) j (LL _ _ (RA.fine j))
      simpa only [wt,Aall,Fin.addCases_left] using Q
    · intro j
      have Q := shrinkB (fun t=>inv (η t) (B j))
        (fun t=>le_of_lt (compact_weight_positive (fun _ : Fin 1=>Z (η t) (B j)) 0)) j (LL _ _ (RB.fine j))
      simpa only [wt,Aall,Fin.addCases_right] using Q
  have BRoom i : ∃ B:R,0≤B ∧ ∃ N,∀ t,N≤t→realAbs (u (η t)*pb.α (η t) i/(g t*γ t i))≤B := by
    have xL := convergent_inverse_of_positive_limit _ _ r₀p GB
    obtain ⟨B,Bp,N,h⟩ := eventual_bound _ _ xL
    refine ⟨2*B,by grind only,N,fun t ht=>?_⟩
    exact macro_basis_entry_boundSixResidual _ _ _ _ _ _ (up _) (pb.ap _ i) (gp t) (mix t).2.1 (cmpB t i).1
      (cmpB t i).2.1 (h t ht).2
  have bRoom i j : ∃ B:R,0≤B ∧ ∃ N,∀ t,N≤t→realAbs (basis t i j/(g t*wt t j))≤B := by
    have zr : ∀ t,realAbs (0/(g t*wt t j))=0 := by intro t;unfold realAbs;split <;> grind only
    refine Fin.cases (motive:=fun i=>∃ B:R,0≤B ∧ ∃ N,∀ t,N≤t→realAbs (basis t i j/(g t*wt t j))≤B) ?_ ?_ i
    · refine Fin.addCases (motive:=fun j=>∃ B:R,0≤B ∧ ∃ N,∀ t,N≤t→realAbs (basis t 0 j/(g t*wt t j))≤B) ?_ ?_ j
      · intro i
        refine ⟨0,AwgnFieldToolkit.le_refl,0,fun t _=>?_⟩
        rw [show basis t 0 (Fin.castAdd (b+1) i)=0 by simp only [basis,Fin.cases_zero,Fin.addCases_left]]
        unfold realAbs
        split <;> grind only
      · intro i;simpa only [basis,wt,Fin.cases_zero,Fin.addCases_right] using BRoom i
    · intro i
      by_cases eq : j=pick i
      · obtain ⟨B,Bp,N,BN⟩ := eventual_bound _ _ (aRoom j)
        refine ⟨B,le_of_lt Bp,N,fun t ht=>?_⟩
        simp only [basis,Fin.cases_succ,eq,ite_true]
        have HH := BN t ht
        rw [eq] at HH
        unfold realAbs
        split <;> grind only
      · exact ⟨0,AwgnFieldToolkit.le_refl,0,fun t _=>by simpa only [basis,Fin.cases_succ,eq,ite_false,zr] using (AwgnFieldToolkit.le_refl : (0:R)≤0)⟩
  have n0 (x : Fin (n+6)→R) : 0≤centroidRawProfile x := centroid_raw_profile_nonneg _
  have ca := nested_pair_coarse_gauges_replay (fun t=>s (η t)) lam (fun t=>pa.major (η t))
    (fun t=>pa.α (η t)) θ (fun t i=>centroidRawProfile (Z (η t) (A i)))
    (fun t=>(mix t).1) (fun t i=>pa.ap (η t) i) (fun t=>pa.major0 (η t))
    (fun t i=>n0 _) (fun t i=>(cmpA t i).2.1) (fun t i=>(cmpA t i).2.2) (fun t i=>pa.majorN (η t) i)
    (LL _ _ pa.majorL)
  have cb := nested_pair_coarse_gauges_replay (fun t=>s (η t)) mu (fun t=>pb.major (η t))
    (fun t=>pb.α (η t)) γ (fun t i=>centroidRawProfile (Z (η t) (B i)))
    (fun t=>(mix t).2.1) (fun t i=>pb.ap (η t) i) (fun t=>pb.major0 (η t))
    (fun t i=>n0 _) (fun t i=>(cmpB t i).2.1) (fun t i=>(cmpB t i).2.2) (fun t i=>pb.majorN (η t) i)
    (LL _ _ pb.majorL)
  obtain ⟨ab,ba'⟩ := opposed_blend_cross_historical_gauge
    (fun t i=>Z (η t) (A i)) (fun t i=>Z (η t) (B i)) (fun t=>pa.α (η t)) θ (fun t=>pb.α (η t)) γ
    (fun t=>s (η t)) (fun t=>w (η t)) (fun t=>u (η t)) lam mu K r₀ (-(dot pa.val pb.val)) r₀p
    (fun t=>wp _) (fun t=>up _) (fun t=>(mix t).1) (fun t=>(mix t).2.1) (fun t=>pa.ap _) (fun t=>pb.ap _)
    (fun t=>pa.am _) (fun t=>pb.am _) (fun t i=>(cmpA t i).2) (fun t i=>(cmpB t i).2)
    (fun t i j=>cap _ _ _ (ag i) (bg j) (Ne.symm (ba j i)))
    (fun i=>LL _ _ (RA.scaleRoom i)) (fun i=>LL _ _ (RB.scaleRoom i)) ratio (LL _ _ deficit)
  let Hist (i j : Fin ((a+1)+(b+1))) : Prop :=
    (NestedPairCoarseGauges (fun t=>s (η t)) (fun t=>wt t i) (fun t=>wt t j)
      (fun t=>centroidRawProfile (Z (η t) (Aall i))) (fun t=>centroidRawProfile (Z (η t) (Aall j)))) ∨
    (NestedDirectedSharpGauges (fun t=>s (η t)) (fun t=>wt t i) (fun t=>wt t j)
      (fun t=>K-dot (Z (η t) (Aall i)) (Z (η t) (Aall j))))
  have history i j : Hist i j := by
    refine Fin.addCases (motive:=fun i=>Hist i j) ?_ ?_ i
    · intro i
      refine Fin.addCases (motive:=fun j=>Hist (Fin.castAdd (b+1) i) j) ?_ ?_ j
      · intro j;left;simpa only [wt,Aall,Fin.addCases_left,Hist] using ca i j
      · intro j;right;simpa only [wt,Aall,Fin.addCases_left,Fin.addCases_right,Hist] using ab i j
    · intro i
      refine Fin.addCases (motive:=fun j=>Hist (Fin.natAdd (a+1) i) j) ?_ ?_ j
      · intro j;right;simpa only [wt,Aall,Fin.addCases_left,Fin.addCases_right,Hist] using ba' j i
      · intro j;left;simpa only [wt,Aall,Fin.addCases_right,Hist] using cb i j
  refine ⟨J,wt,g,basis,gp,Wp,Wm,?_,probe,small,sr,(fun i j _=>history i j),bRoom,rawBasis⟩
  intro i j
  change RealConverges (fun t=>s (η t)*s (η t)*zeroSelfDeficit (fun l=>Z (η t) (Aall l)) K i j*
    wt t j/wt t i) 0
  simpa only [roweq,wt] using rate i j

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
