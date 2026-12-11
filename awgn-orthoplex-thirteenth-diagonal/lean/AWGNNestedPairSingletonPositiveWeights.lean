import AWGNNestedExactNormalCancel
import AWGNEighthPairSingletonOwnerMaps

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg mul_le_mul_of_nonneg_right div_mul_cancel)

private theorem nested_div_positive (x y : R) (xp : 0<x) (yp : 0<y) : 0<x/y :=
  (dual_positive_quantities_nonzero _ _ xp yp).2.2.2

/-- Positive weights survive a small signed relative perturbation. -/
theorem nested_signed_weights_of_small_relative {a : Nat}
    (u d : Nat→Fin a→R) (up : ∀ t i,0<u t i)
    (dl : ∀ i,RealConverges (fun t=>d t i/u t i) 0) :
    ∃ J : Nat,∀ t i,0<u (t+J) i+d (t+J) i ∧
      u (t+J) i≤2*(u (t+J) i+d (t+J) i) ∧ u (t+J) i+d (t+J) i≤2*u (t+J) i := by
  obtain ⟨J,H⟩ := general_finite_common_tail
    (fun t i=>d t i/u t i-0<1/2 ∧ 0-d t i/u t i<1/2)
    (fun i=>dl i (1/2) (by grind only))
  refine ⟨J,fun t i=>?_⟩
  have H := H (t+J) (by omega) i
  have p := up (t+J) i
  have E := div_mul_cancel (a:=d (t+J) i) (show u (t+J) i≠0 by grind only)
  have L := mul_le_mul_of_nonneg_right (le_of_lt H.1) (le_of_lt p)
  have B := mul_le_mul_of_nonneg_right (le_of_lt H.2) (le_of_lt p)
  have m := div_mul_cancel (a:=(1:R)) (b:=2) (by grind only)
  have G : u (t+J) i/2>0 := nested_div_positive _ _ p (by grind only)
  have Q := div_mul_cancel (a:=u (t+J) i) (b:=2) (by grind only)
  grind only

theorem nested_signed_correction_ratio {k : Nat}
    (c κ δ : Nat→R) (w : Nat→Fin k→R) (wl : ∀ t i,0<w t i) (kp : ∀ t,0<κ t)
    (cl : RealConverges c 0)
    (small : ∀ i,∃ N,∀ t,N≤t→0≤δ t/(κ t*w t i) ∧ δ t/(κ t*w t i)≤2) :
    ∀ i,RealConverges (fun t=>(c t*δ t/κ t)/w t i) 0 := by
  intro i
  have L := vanishing_times_eventually_bounded_nonnegative _ _ 2 (by grind only)
    cl (small i)
  have E : (fun t=>c t*(δ t/(κ t*w t i)))=(fun t=>(c t*δ t/κ t)/w t i) := by
    funext t
    have kw := mul_pos (kp t) (wl t i)
    have A := div_mul_cancel (a:=δ t) (show κ t*w t i≠0 by grind only)
    have B := div_mul_cancel (a:=c t*δ t) (show κ t≠0 by have H:=kp t;grind only)
    have C := div_mul_cancel (a:=c t*δ t/κ t) (show w t i≠0 by have H:=wl t i;grind only)
    have D := div_mul_cancel (a:=1) (show κ t*w t i≠0 by grind only)
    have Q := congrArg (fun x:R=>x*(1/(κ t*w t i))) (show
      (c t*(δ t/(κ t*w t i)))*(κ t*w t i)=((c t*δ t/κ t)/w t i)*(κ t*w t i) by grind only)
    grind only
  rwa [E] at L

set_option maxHeartbeats 6500000 in
/-- Make the algebraic residual relation a positive five-atom mixture.
The two pre-existing internal shapes are preserved up to a factor two. -/
theorem nested_pair_singleton_four_columns_positive {d : Nat}
    (A B : Nat→Fin 2→Fin d→R) (D : Nat→Fin d→R)
    (Θ β : Nat→Fin 2→R) (μ κ u δA z δB : Nat→R)
    (cA cD cB cR : Nat→R) (c : R)
    (Θp : ∀ t i,0<Θ t i) (βp : ∀ t i,0<β t i) (μp : ∀ t,0<μ t)
    (kp : ∀ t,0<κ t) (up : ∀ t,0<u t) (rp : ∀ t,0<cR t)
    (cp : 0<c) (cL : RealConverges cR c)
    (aL : RealConverges cA 0) (dL : RealConverges cD 0) (bL : RealConverges cB 0)
    (roomA : ∀ i,∃ N,∀ t,N≤t→0≤δA t/(κ t*Θ t i) ∧ δA t/(κ t*Θ t i)≤2)
    (roomD : ∃ N,∀ t,N≤t→0≤z t/(κ t*μ t) ∧ z t/(κ t*μ t)≤2)
    (roomB : ∀ i,∃ N,∀ t,N≤t→0≤δB t/(u t*β t i) ∧ δB t/(u t*β t i)≤2)
    (eq : ∀ t j,κ t*(coordinates (A t) (Θ t) j+μ t*D t j)+
      (cA t*(δA t*(A t 0 j-A t 1 j))+
       (cD t*(z t*D t j)+(cB t*(δB t*(B t 0 j-B t 1 j))+
        cR t*(u t*coordinates (B t) (β t) j))))=0) :
    let rr := fun t=>cR t*u t/κ t
    let ap : Nat→Fin 2→R := fun t=>Fin.cases (Θ t 0+cA t*δA t/κ t) (fun _ : Fin 1=>Θ t 1-cA t*δA t/κ t)
    let dm := fun t=>μ t+cD t*z t/κ t
    let bp : Nat→Fin 2→R := fun t=>Fin.cases (rr t*β t 0+cB t*δB t/κ t) (fun _ : Fin 1=>rr t*β t 1-cB t*δB t/κ t)
    (∀ t,0<rr t) ∧ RealConverges (fun t=>κ t*rr t/u t) c ∧
    (∀ t j,coordinates (A t) (ap t) j+dm t*D t j+coordinates (B t) (bp t) j=0) ∧
    (∃ J,∀ t i,J≤t→0<ap t i ∧ Θ t i≤2*ap t i ∧ ap t i≤2*Θ t i) ∧
    (∃ J,∀ t,J≤t→0<dm t ∧ μ t≤2*dm t ∧ dm t≤2*μ t) ∧
    (∃ J,∀ t i,J≤t→0<bp t i ∧ rr t*β t i≤2*bp t i ∧ bp t i≤2*(rr t*β t i)) := by
  intro rr ap dm bp
  have rrP t : 0<rr t := nested_div_positive _ _ (mul_pos (rp t) (up t)) (kp t)
  have rrE t : rr t*κ t=cR t*u t := div_mul_cancel (by have H:=kp t;grind only)
  have ratio : RealConverges (fun t=>κ t*rr t/u t) c := by
    have E : (fun t=>κ t*rr t/u t)=cR := by
      funext t
      have A := div_mul_cancel (a:=κ t*rr t) (show u t≠0 by have H:=up t;grind only)
      have B := div_mul_cancel (a:=1) (show u t≠0 by have H:=up t;grind only)
      have H := congrArg (fun q:R=>q*(1/u t)) A
      have K := rrE t
      grind only
    rwa [E]
  let eA := fun t=>cA t*δA t/κ t
  let eD := fun t=>cD t*z t/κ t
  let eB := fun t=>cB t*δB t/κ t
  have lrA := nested_signed_correction_ratio cA κ δA Θ Θp kp aL roomA
  have lrD := nested_signed_correction_ratio (k:=1) cD κ z (fun t _=>μ t) (fun t _=>μp t) kp dL (fun _=>roomD)
  have inv := convergent_inverse_of_positive_limit cR c cp cL
  have lr0 := limit_mul _ _ _ _ bL inv
  rw [AwgnFieldToolkit.zero_mul] at lr0
  let eBr := fun t=>cB t*(1/cR t)
  have lrB' := nested_signed_correction_ratio eBr u δB β βp up lr0 roomB
  have br i :
      (fun t=>eB t/(rr t*β t i))=(fun t=>(eBr t*δB t/u t)/β t i) := by
    funext t
    have K := div_mul_cancel (a:=cB t*δB t) (show κ t≠0 by have H:=kp t;grind only)
    have P := mul_pos (rrP t) (βp t i)
    have R1 := div_mul_cancel (a:=eB t) (show rr t*β t i≠0 by grind only)
    have U := div_mul_cancel (a:=eBr t*δB t) (show u t≠0 by have H:=up t;grind only)
    have B := div_mul_cancel (a:=eBr t*δB t/u t) (show β t i≠0 by have H:=βp t i;grind only)
    have I := div_mul_cancel (a:=1) (show cR t≠0 by have H:=rp t;grind only)
    have D := div_mul_cancel (a:=1) (show (rr t*β t i)*κ t≠0 by have H:=mul_pos P (kp t);grind only)
    have E := rrE t
    let x := eB t/(rr t*β t i)
    let y := (eBr t*δB t/u t)/β t i
    have X : x*((rr t*β t i)*κ t)=cB t*δB t := by dsimp only [x,eB] at *;grind only
    have Y : y*((rr t*β t i)*κ t)=cB t*δB t := by dsimp only [y,eBr] at *;grind only
    have Z := congrArg (fun v:R=>v*(1/((rr t*β t i)*κ t))) (X.trans Y.symm)
    grind only
  have lrB i : RealConverges (fun t=>eB t/(rr t*β t i)) 0 := by rw [br];exact lrB' i
  let signed (e : Nat→R) : Nat→Fin 2→R := fun t=>Fin.cases (e t) (fun _ : Fin 1=> -(e t))
  have signedL (e : Nat→R) (base : Nat→Fin 2→R)
      (L : ∀ i,RealConverges (fun t=>e t/base t i) 0) :
      ∀ i,RealConverges (fun t=>signed e t i/base t i) 0 := by
    intro i
    refine Fin.cases (L 0) (fun j=>?_) i
    have J := limit_neg _ _ (L j.succ)
    have E : (fun t=> -(e t/base t j.succ))=(fun t=>signed e t j.succ/base t j.succ) := by
      funext t
      change -(e t/base t j.succ)= -(e t)/base t j.succ
      grind only
    rwa [E,show -(0:R)=0 by grind only] at J
  have αEq t : ap t=(fun i=>Θ t i+signed eA t i) := by
    funext i
    refine Fin.cases rfl (fun j=>?_) i
    have J : j.succ=(1:Fin 2) := Fin.ext (by have K:=j.isLt;change j.val+1=1;omega)
    rw [J]
    change Θ t 1-eA t=Θ t 1+ -(eA t)
    grind only
  have βEq t : bp t=(fun i=>rr t*β t i+signed eB t i) := by
    funext i
    refine Fin.cases rfl (fun j=>?_) i
    have J : j.succ=(1:Fin 2) := Fin.ext (by have K:=j.isLt;change j.val+1=1;omega)
    rw [J]
    change rr t*β t 1-eB t=rr t*β t 1+ -(eB t)
    grind only
  have qA := nested_signed_weights_of_small_relative Θ (signed eA) Θp (signedL _ _ lrA)
  have qD := nested_signed_weights_of_small_relative (fun t (_ : Fin 1)=>μ t) (fun t _=>eD t)
    (fun t _=>μp t) (fun i=>lrD i)
  have qB := nested_signed_weights_of_small_relative (fun t i=>rr t*β t i) (signed eB)
    (fun t i=>mul_pos (rrP t) (βp t i)) (signedL _ _ lrB)
  refine ⟨rrP,ratio,?_,?_,?_,?_⟩
  · intro t j
    have g (X : Fin 2→Fin d→R) (a : Fin 2→R) :
        coordinates X a j=a 0*X 0 j+a 1*X 1 j := by
      unfold coordinates
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
        AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      rfl
    have H := eq t j
    have ka := div_mul_cancel (a:=cA t*δA t) (show κ t≠0 by have H:=kp t;grind only)
    have kd := div_mul_cancel (a:=cD t*z t) (show κ t≠0 by have H:=kp t;grind only)
    have kb := div_mul_cancel (a:=cB t*δB t) (show κ t≠0 by have H:=kp t;grind only)
    have kr := rrE t
    have X : coordinates (A t) (ap t) j=coordinates (A t) (Θ t) j+eA t*(A t 0 j-A t 1 j) := by
      rw [g,g]
      change (Θ t 0+eA t)*A t 0 j+(Θ t 1-eA t)*A t 1 j=_
      grind only
    have Y : coordinates (B t) (bp t) j=rr t*coordinates (B t) (β t) j+eB t*(B t 0 j-B t 1 j) := by
      rw [g,g]
      change (rr t*β t 0+eB t)*B t 0 j+(rr t*β t 1-eB t)*B t 1 j=_
      grind only
    rw [X,Y]
    have E : dm t=μ t+eD t := rfl
    rw [E]
    have ka' : eA t*κ t=cA t*δA t := ka
    have kb' : eB t*κ t=cB t*δB t := kb
    have kd' : eD t*κ t=cD t*z t := kd
    let L := coordinates (A t) (Θ t) j+eA t*(A t 0 j-A t 1 j)+(μ t+eD t)*D t j+
      (rr t*coordinates (B t) (β t) j+eB t*(B t 0 j-B t 1 j))
    have M : κ t*L=0 := by
      calc
        _ = κ t*(coordinates (A t) (Θ t) j+μ t*D t j)+
            ((eA t*κ t)*(A t 0 j-A t 1 j)+((eD t*κ t)*D t j+
              ((eB t*κ t)*(B t 0 j-B t 1 j)+(rr t*κ t)*coordinates (B t) (β t) j))) := by
          dsimp only [L]
          grind only
        _ = _ := by
          rw [ka',kd',kb',kr]
          exact (by grind only)
    change L=0
    have K := div_mul_cancel (a:=1) (show κ t≠0 by have H:=kp t;grind only)
    have J := congrArg (fun x:R=>x*(1/κ t)) M
    grind only
  · obtain ⟨J,H⟩ := qA
    refine ⟨J,fun t i ht=>?_⟩
    have T := H (t-J) i
    rw [Nat.sub_add_cancel ht] at T
    rwa [αEq]
  · obtain ⟨J,H⟩ := qD
    refine ⟨J,fun t ht=>?_⟩
    have T := H (t-J) 0
    rw [Nat.sub_add_cancel ht] at T
    exact T
  · obtain ⟨J,H⟩ := qB
    refine ⟨J,fun t i ht=>?_⟩
    have T := H (t-J) i
    rw [Nat.sub_add_cancel ht] at T
    rwa [βEq]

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
