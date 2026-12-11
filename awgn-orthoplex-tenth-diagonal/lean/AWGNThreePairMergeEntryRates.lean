import AWGNCorrectedMergeRatePacket
import AWGNWeightedDeficitRowBudget
import AWGNScaledOwnerEntryBounds
import AWGNWeightedAssembledFrame

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_pos mul_nonneg div_mul_cancel mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

private theorem square_nonnegative (x : R) : 0≤x*x := by
  by_cases P : 0≤x
  · exact mul_nonneg P P
  · have H := mul_nonneg (show 0≤ -x by grind only) (show 0≤ -x by grind only)
    grind only

set_option maxHeartbeats 3300000 in
private theorem rate_ratio_comparable (D x y X Y : Nat→R)
    (D0 : ∀ t,0≤D t) (xp : ∀ t,0<x t) (_yp : ∀ t,0<y t)
    (Xp : ∀ t,0<X t) (Yp : ∀ t,0<Y t)
    (cx : ∀ t,x t≤2*X t) (cy : ∀ t,Y t≤2*y t)
    (h : RealConverges (fun t=>D t*y t/x t) 0) :
    RealConverges (fun t=>D t*Y t/X t) 0 := by
  apply scaled_bound_limit_zero _ _ (dual_scale_const_limit _ 4 h)
    (fun t=>frame_div_nonnegative _ _ (mul_nonneg (D0 t) (le_of_lt (Yp t))) (Xp t))
  intro t
  have p := xp t
  have q := Xp t
  have C := div_mul_cancel (a:=D t*Y t) (show X t≠0 by grind only)
  have B := div_mul_cancel (a:=D t*y t) (show x t≠0 by grind only)
  have F := mul_le_mul_of_nonneg_right (cx t) (le_of_lt (Yp t))
  have G := mul_le_mul_of_nonneg_left (cy t) (le_of_lt q)
  have H := mul_le_mul_of_nonneg_left G (show (0:R)≤2 by grind only)
  have J := mul_le_mul_of_nonneg_left (le_trans F (show 2*X t*Y t≤4*X t*y t by grind only)) (D0 t)
  apply positive_scale_le_cancel (mul_pos p q)
  grind only

set_option maxHeartbeats 4700000 in
private theorem merge_within_pair_rate {a d : Nat}
    (A : Nat→Fin a→Fin d→R) (α : Nat→Fin a→R) (s LA : Nat→R) (K : R)
    (K0 : 0≤K) (ap : ∀ t i,0<α t i) (LA0 : ∀ t,0≤LA t)
    (lead : ∀ t i,centroidRawProfile (A t i)≤LA t*α t i)
    (cap : ∀ t i j,i≠j→dot (A t i) (A t j)≤K)
    (shr : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (A t i))) 0) :
    ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (A t) K i j*α t j/α t i) 0 := by
  intro i j
  apply scaled_bound_limit_zero _ _ (dual_scale_const_limit _ (K+1) shr)
  · intro t
    have D0 : 0≤zeroSelfDeficit (A t) K i j := by
      unfold zeroSelfDeficit
      split
      · exact AwgnFieldToolkit.le_refl
      · have J := cap t i j ‹i≠j›;grind only
    have Q := square_nonnegative (s t)
    exact frame_div_nonnegative _ _ (mul_nonneg (mul_nonneg Q D0) (le_of_lt (ap t j))) (ap t i)
  · intro t
    have N0 l : 0≤centroidRawProfile (A t l) :=
      le_trans (by grind only : (0:R)≤1) (site_profile_ge_one (fun _ : Fin 1=>A t l) 0)
    have KP : 0≤K+1 := by grind only
    have DD : zeroSelfDeficit (A t) K i j≤(K+1)*centroidRawProfile (A t i)*centroidRawProfile (A t j) := by
      unfold zeroSelfDeficit
      split
      · exact mul_nonneg (mul_nonneg KP (N0 i)) (N0 j)
      · exact centroid_deficit_profile_bound _ _ K K0
    have T := finite_sum_entry_le (fun i=>α t i*centroidRawProfile (A t i))
      (fun i=>mul_nonneg (le_of_lt (ap t i)) (N0 i)) j
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (lead t i) KP) (N0 j)
    have G := le_trans DD (show (K+1)*centroidRawProfile (A t i)*centroidRawProfile (A t j)≤
      (K+1)*(LA t*α t i)*centroidRawProfile (A t j) from H)
    have Q := square_nonnegative (s t)
    have X := mul_le_mul_of_nonneg_left G (mul_nonneg Q (le_of_lt (ap t j)))
    have Y := mul_le_mul_of_nonneg_left T (mul_nonneg (mul_nonneg KP Q) (LA0 t))
    have I := mul_le_mul_of_nonneg_right Y (le_of_lt (ap t i))
    have D := div_mul_cancel (a:=s t*s t*zeroSelfDeficit (A t) K i j*α t j)
      (show α t i≠0 by have J:=ap t i;grind only)
    apply positive_scale_le_cancel (ap t i)
    grind only

set_option maxHeartbeats 6700000 in
theorem balanced_pair_merge_entry_rates {a b d : Nat}
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin b→Fin d→R)
    (α θ : Nat→Fin a→R) (β γ : Nat→Fin b→R)
    (s w u lam mu LA LB : Nat→R) (K c g : R)
    (K0 : 0≤K) (cp : 0<c)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t)
    (ap : ∀ t i,0<α t i) (bp : ∀ t j,0<β t j) (tp : ∀ t i,0<θ t i) (gp : ∀ t j,0<γ t j)
    (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (ca : ∀ t i,lam t*α t i≤2*θ t i ∧ θ t i≤2*(lam t*α t i))
    (cb : ∀ t i,mu t*β t i≤2*γ t i ∧ γ t i≤2*(mu t*β t i))
    (LA0 : ∀ t,0≤LA t) (LB0 : ∀ t,0≤LB t)
    (majA : ∀ t i,centroidRawProfile (A t i)≤LA t*α t i)
    (majB : ∀ t i,centroidRawProfile (B t i)≤LB t*β t i)
    (capA : ∀ t i j,i≠j→dot (A t i) (A t j)≤K)
    (capB : ∀ t i j,i≠j→dot (B t i) (B t j)≤K)
    (cross : ∀ t i j,dot (A t i) (B t j)≤K)
    (shrA : RealConverges (fun t=>s t*s t*LA t*finSum (fun i=>α t i*centroidRawProfile (A t i))) 0)
    (shrB : RealConverges (fun t=>s t*s t*LB t*finSum (fun i=>β t i*centroidRawProfile (B t i))) 0)
    (aL : ∀ i,RealConverges (fun t=>s t/(w t*α t i)) 0)
    (bL : ∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0)
    (rL : RealConverges (fun t=>w t*(mu t/lam t)/u t) c)
    (dL : RealConverges (fun t=>w t*u t*(K-dot (coordinates (A t) (α t)) (coordinates (B t) (β t)))) g) :
    let P : Nat→Fin (a+b)→Fin d→R := fun t=>Fin.addCases (A t) (B t)
    let z : Nat→Fin (a+b)→R := fun t=>Fin.addCases (θ t) (γ t)
    ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (P t) K i j*z t j/z t i) 0 := by
  intro P z
  have can (k : R) (kp : 0<k) (D a b : R) :
      D*(k*b)/(k*a)=D*b/a := by
    by_cases ap : a=0
    · subst a;simp only [AwgnFieldToolkit.mul_zero,Lean.Grind.Field.div_zero]
    · have H := div_mul_cancel (a:=D*(k*b)) (show k*a≠0 by
        intro J;have T := div_mul_cancel (a:=(1:R)) (show k≠0 by grind only)
        have V := congrArg (fun x:R=>x*(1/k)) J
        grind only)
      have J := div_mul_cancel (a:=D*b) ap
      have E := div_mul_cancel (a:=(1:R)) (show k*a≠0 by
        intro J;have T := div_mul_cancel (a:=(1:R)) (show k≠0 by grind only)
        have V := congrArg (fun x:R=>x*(1/k)) J
        grind only)
      have V := congrArg (fun x:R=>x*(1/(k*a))) (show (D*(k*b)/(k*a))*(k*a)=(D*b/a)*(k*a) by grind only)
      grind only
  let D := fun t=>K-dot (coordinates (A t) (α t)) (coordinates (B t) (β t))
  let r := fun t=>mu t/lam t
  have lmp t : 0<r t := (dual_positive_quantities_nonzero _ _ (mp t) (lp t)).2.2.2
  have entry t i j := (dual_cross_deficit_entry_budget (A t) (B t) (α t) (β t) K
    (fun i=>le_of_lt (ap t i)) (fun i=>le_of_lt (bp t i)) (am t) (bm t) (cross t)).2 i j
  have crossRoom i j := corrected_dual_ratio_cross_room s w u r (fun t=>α t i) (fun t=>β t j) D c g cp
    (fun t=>by have X:=wp t;grind only) (fun t=>by have X:=up t;grind only) (fun t=>by have X:=lmp t;grind only)
    (fun t=>by have X:=ap t i;grind only) (fun t=>by have X:=bp t j;grind only) rL dL (aL i) (bL j)
  have baseAB i j : RealConverges (fun t=>s t*s t*(K-dot (A t i) (B t j))*(mu t*β t j)/(lam t*α t i)) 0 := by
    apply scaled_bound_limit_zero _ _ (crossRoom i j).1
    · intro t
      exact frame_div_nonnegative _ _ (mul_nonneg (mul_nonneg (square_nonnegative (s t))
        (by have P:=cross t i j;grind only)) (le_of_lt (mul_pos (mp t) (bp t j)))) (mul_pos (lp t) (ap t i))
    · intro t
      have p := mul_pos (lp t) (ap t i)
      have q := mul_pos (ap t i) (ap t i)
      have ln : lam t≠0 := by have P:=lp t;grind only
      have H := div_mul_cancel (a:=mu t) ln
      change r t*lam t=mu t at H
      have X := div_mul_cancel (a:=s t*s t*D t) (show α t i*α t i≠0 by grind only)
      have Y := div_mul_cancel (a:=s t*s t*(K-dot (A t i) (B t j))*(mu t*β t j))
        (show lam t*α t i≠0 by grind only)
      have E := mul_le_mul_of_nonneg_left (entry t i j) (mul_nonneg (square_nonnegative (s t)) (le_of_lt (mp t)))
      dsimp only [D] at X
      apply positive_scale_le_cancel (mul_pos p q)
      have Q := mul_le_mul_of_nonneg_right E (le_of_lt (ap t i))
      grind only
  have baseBA i j : RealConverges (fun t=>s t*s t*(K-dot (B t j) (A t i))*(lam t*α t i)/(mu t*β t j)) 0 := by
    apply scaled_bound_limit_zero _ _ (crossRoom i j).2
    · intro t
      rw [dot_comm (B t j)]
      exact frame_div_nonnegative _ _ (mul_nonneg (mul_nonneg (square_nonnegative (s t))
        (by have P:=cross t i j;grind only)) (le_of_lt (mul_pos (lp t) (ap t i)))) (mul_pos (mp t) (bp t j))
    · intro t
      rw [dot_comm (B t j)]
      have p := mul_pos (mp t) (bp t j)
      have q := mul_pos (bp t j) (bp t j)
      have rn : r t≠0 := by have P:=lmp t;grind only
      have H := div_mul_cancel (a:=mu t) (show lam t≠0 by have P:=lp t;grind only)
      change r t*lam t=mu t at H
      have X := div_mul_cancel (a:=s t*s t*D t) (show β t j*β t j≠0 by grind only)
      have J := div_mul_cancel (a:=s t*s t*D t/(β t j*β t j)) rn
      have Y := div_mul_cancel (a:=s t*s t*(K-dot (A t i) (B t j))*(lam t*α t i))
        (show mu t*β t j≠0 by grind only)
      have E := mul_le_mul_of_nonneg_left (entry t i j) (mul_nonneg (square_nonnegative (s t)) (le_of_lt (lp t)))
      apply positive_scale_le_cancel (mul_pos p q)
      have Q := mul_le_mul_of_nonneg_right E (le_of_lt (bp t j))
      grind only
  have weightsA t i : 0<lam t*α t i := mul_pos (lp t) (ap t i)
  have weightsB t i : 0<mu t*β t i := mul_pos (mp t) (bp t i)
  have same {k : Nat} (C : Nat→Fin k→Fin d→R) (α θ : Nat→Fin k→R) (lam : Nat→R)
      (lp : ∀ t,0<lam t) (ap : ∀ t i,0<α t i) (tp : ∀ t i,0<θ t i)
      (cap : ∀ t i j,i≠j→dot (C t i) (C t j)≤K)
      (cmp : ∀ t i,lam t*α t i≤2*θ t i ∧ θ t i≤2*(lam t*α t i))
      (base : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (C t) K i j*α t j/α t i) 0) i j :
      RealConverges (fun t=>s t*s t*zeroSelfDeficit (C t) K i j*θ t j/θ t i) 0 := by
    have D0 t : 0≤s t*s t*zeroSelfDeficit (C t) K i j := by
      apply mul_nonneg (square_nonnegative _)
      unfold zeroSelfDeficit
      split
      · exact AwgnFieldToolkit.le_refl
      · have H:=cap t i j ‹i≠j›;grind only
    apply rate_ratio_comparable _ (fun t=>lam t*α t i) (fun t=>lam t*α t j) _ _ D0
      (fun t=>mul_pos (lp t) (ap t i)) (fun t=>mul_pos (lp t) (ap t j)) (fun t=>tp t i) (fun t=>tp t j)
      (fun t=>(cmp t i).1) (fun t=>(cmp t j).2)
    have E t := can (lam t) (lp t) (s t*s t*zeroSelfDeficit (C t) K i j) (α t i) (α t j)
    simpa only [E] using base i j
  have AB i j := rate_ratio_comparable (fun t=>s t*s t*(K-dot (A t i) (B t j)))
    (fun t=>lam t*α t i) (fun t=>mu t*β t j) (fun t=>θ t i) (fun t=>γ t j)
    (fun t=>mul_nonneg (square_nonnegative _) (by have H:=cross t i j;grind only))
    (fun t=>weightsA t i) (fun t=>weightsB t j) (fun t=>tp t i) (fun t=>gp t j)
    (fun t=>(ca t i).1) (fun t=>(cb t j).2) (baseAB i j)
  have BA i j := rate_ratio_comparable (fun t=>s t*s t*(K-dot (B t j) (A t i)))
    (fun t=>mu t*β t j) (fun t=>lam t*α t i) (fun t=>γ t j) (fun t=>θ t i)
    (fun t=>mul_nonneg (square_nonnegative _) (by rw [dot_comm];have H:=cross t i j;grind only))
    (fun t=>weightsB t j) (fun t=>weightsA t i) (fun t=>gp t j) (fun t=>tp t i)
    (fun t=>(cb t j).1) (fun t=>(ca t i).2) (baseBA i j)
  let L := fun i j=>RealConverges (fun t=>s t*s t*zeroSelfDeficit (P t) K i j*z t j/z t i) 0
  intro i j
  change L i j
  refine Fin.addCases (motive:=fun i=>L i j) ?_ ?_ i
  · intro i
    refine Fin.addCases (motive:=fun j=>L (Fin.castAdd b i) j) ?_ ?_ j
    · intro j
      have E : ∀ t,zeroSelfDeficit (P t) K (Fin.castAdd b i) (Fin.castAdd b j)=zeroSelfDeficit (A t) K i j := by
        intro t;by_cases H : i=j
        · subst j;simp [zeroSelfDeficit]
        · have neq : Fin.castAdd b i≠Fin.castAdd b j := fun e=>H (Fin.ext (congrArg (fun a : Fin (a+b)=>a.val) e))
          simp only [zeroSelfDeficit,H,neq,ite_false,P,Fin.addCases_left]
      simpa only [L,E,z,Fin.addCases_left] using same A α θ lam lp ap tp capA ca
        (merge_within_pair_rate A α s LA K K0 ap LA0 majA capA shrA) i j
    · intro j
      have N : Fin.castAdd b i≠Fin.natAdd a j := by
        intro E;have H := congrArg (fun a : Fin (a+b)=>a.val) E
        change i.val=a+j.val at H
        have Z:=i.isLt;omega
      simpa only [L,zeroSelfDeficit,N,ite_false,P,z,Fin.addCases_left,Fin.addCases_right] using AB i j
  · intro i
    refine Fin.addCases (motive:=fun j=>L (Fin.natAdd a i) j) ?_ ?_ j
    · intro j
      have N : Fin.natAdd a i≠Fin.castAdd b j := by
        intro E;have H := congrArg (fun a : Fin (a+b)=>a.val) E
        change a+i.val=j.val at H
        have Z:=j.isLt;omega
      simpa only [L,zeroSelfDeficit,N,ite_false,P,z,Fin.addCases_left,Fin.addCases_right] using BA j i
    · intro j
      have E : ∀ t,zeroSelfDeficit (P t) K (Fin.natAdd a i) (Fin.natAdd a j)=zeroSelfDeficit (B t) K i j := by
        intro t;by_cases H : i=j
        · subst j;simp [zeroSelfDeficit]
        · have neq : Fin.natAdd a i≠Fin.natAdd a j := by
            intro E;have T := congrArg (fun a : Fin (a+b)=>a.val) E
            change a+i.val=a+j.val at T
            exact H (Fin.ext (by omega))
          simp only [zeroSelfDeficit,H,neq,ite_false,P,Fin.addCases_right]
      simpa only [L,E,z,Fin.addCases_right] using same B β γ mu mp bp gp capB cb
        (merge_within_pair_rate B β s LB K K0 bp LB0 majB capB shrB) i j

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
