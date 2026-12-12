import AWGNManyCenteredGroupsMovingBalance
import AWGNRetunedMergeInheritsActualRates
import AWGNNestedSharpFromActualRate

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

set_option maxHeartbeats 13000000 in
theorem many_centered_groups_flat_reference_entry_rates {a m d : Nat}
    (arity : Fin m→Nat) (ι : (k : Fin m)→Fin (arity k+1)→Fin a)
    (cover : ∀ i,∃ k j,ι k j=i) (inj : ∀ k,Function.Injective (ι k))
    (dis : ∀ k l,k≠l→∀ i j,ι k i≠ι l j)
    (A : Nat→Fin a→Fin d→R) (s : Nat→R) (K : R)
    (α : Nat→(k : Fin m)→Fin (arity k+1)→R) (w : Nat→Fin m→R) (ref : Nat→Fin a→R)
    (ap : ∀ t k i,0<α t k i) (am : ∀ t k,finSum (α t k)=1) (wp : ∀ t k,0<w t k)
    (rf : ∀ t k i,ref t (ι k i)=w t k*α t k i)
    (cap : ∀ t i j,i≠j→dot (A t i) (A t j)≤K)
    (within : ∀ k i j,RealConverges (fun t=>s t*s t*
      zeroSelfDeficit (fun i=>A t (ι k i)) K i j*α t k j/α t k i) 0)
    (room : ∀ k i,RealConverges (fun t=>s t/(w t k*α t k i)) 0)
    (g : Fin m→Fin m→R)
    (cross : ∀ k l,k≠l→RealConverges (fun t=>w t k*w t l*
      (K-dot (coordinates (fun i=>A t (ι k i)) (α t k)) (coordinates (fun i=>A t (ι l i)) (α t l)))) (g k l)) :
    ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (A t) K i j*ref t j/ref t i) 0 := by
  intro i j
  obtain ⟨k,i,rfl⟩ := cover i
  obtain ⟨l,j,rfl⟩ := cover j
  by_cases e : k=l
  · subst l
    have eq t : s t*s t*zeroSelfDeficit (A t) K (ι k i) (ι k j)*ref t (ι k j)/ref t (ι k i)=
        s t*s t*zeroSelfDeficit (fun i=>A t (ι k i)) K i j*α t k j/α t k i := by
      have h : zeroSelfDeficit (A t) K (ι k i) (ι k j)=zeroSelfDeficit (fun i=>A t (ι k i)) K i j := by
        by_cases same : i=j
        · subst j;simp only [zeroSelfDeficit,ite_true]
        · have ne : ι k i≠ι k j := fun h=>same (inj k h)
          simp only [zeroSelfDeficit,same,ne,ite_false]
      rw [rf,rf,h]
      let T := s t*s t*zeroSelfDeficit (fun i=>A t (ι k i)) K i j
      change T*(w t k*α t k j)/(w t k*α t k i)=T*α t k j/α t k i
      have wp' := wp t k
      have ap' := ap t k i
      have n : w t k*α t k i≠0 := by have p:=mul_pos wp' ap';grind only
      have L := div_mul_cancel (a:=T*(w t k*α t k j)) n
      have H := div_mul_cancel (a:=T*α t k j) (show α t k i≠0 by grind only)
      have I := div_mul_cancel (a:=(1:R)) n
      grind only
    simpa only [eq] using within k i j
  · let X := fun t i=>A t (ι k i)
    let Y := fun t j=>A t (ι l j)
    let αX := fun t i=>α t k i
    let αY := fun t i=>α t l i
    let u := fun t=>w t k
    let v := fun t=>w t l
    let θ := fun t i=>u t*αX t i
    let ψ := fun t i=>v t*αY t i
    have op : RealConverges (fun t=>u t*(v t/u t)/v t) 1 := by
      have eq t : u t*(v t/u t)/v t=1 := by
        have nu : u t≠0 := by have e:=wp t k;change 0<u t at e;grind only
        have nv : v t≠0 := by have e:=wp t l;change 0<v t at e;grind only
        have A := div_mul_cancel (a:=v t) nu
        have B := div_mul_cancel (a:=u t*(v t/u t)) nv
        have C := div_mul_cancel (a:=(1:R)) nv
        grind only
      simpa only [eq] using limit_const (1:R)
    have ax t i : 0<θ t i := mul_pos (wp t k) (ap t k i)
    have ay t i : 0<ψ t i := mul_pos (wp t l) (ap t l i)
    have bound (x:R) (hx : 0<x) : x≤2*x ∧ x≤2*x := by grind only
    have out := retuned_merge_inherits_actual_entry_rates X Y αX θ αY ψ s u v u v K 1 (g k l) (by grind only)
      (fun t=>wp t k) (fun t=>wp t l) (fun t=>wp t k) (fun t=>wp t l)
      (fun t=>ap t k) (fun t=>ap t l) ax ay (fun t=>am t k) (fun t=>am t l)
      (fun t i=>bound _ (ax t i)) (fun t i=>bound _ (ay t i))
      (fun t i j ne=>cap t _ _ (fun h=>ne (inj k h))) (fun t i j ne=>cap t _ _ (fun h=>ne (inj l h)))
      (fun t i j=>cap t _ _ (dis k l e i j)) (within k) (within l) (room k) (room l) op (cross k l e)
    have res := out (Fin.castAdd (arity l+1) i) (Fin.natAdd (arity k+1) j)
    have neq : Fin.castAdd (arity l+1) i≠Fin.natAdd (arity k+1) j := by
      intro e
      have z := congrArg Fin.val e
      change i.val=arity k+1+j.val at z
      have h:=i.isLt
      omega
    have eq t : zeroSelfDeficit (Fin.addCases (X t) (Y t)) K
        (Fin.castAdd (arity l+1) i) (Fin.natAdd (arity k+1) j)=zeroSelfDeficit (A t) K (ι k i) (ι l j) := by
      simp only [zeroSelfDeficit,neq,ite_false,dis k l e i j,Fin.addCases_left,Fin.addCases_right,X,Y]
    simpa only [Fin.addCases_left,Fin.addCases_right,eq,rf,θ,ψ,u,v,αX,αY] using res

set_option maxHeartbeats 11000000 in
theorem many_centered_group_finished_weights {a b h d : Nat}
    (A V : Nat→Fin a→Fin d→R) (s : Nat→R) (K : R) (ix : Fin a)
    (owner : Fin a→Option (Fin b)) (ref : Nat→Fin a→R) (rp : ∀ t i,0<ref t i)
    (E : Fin b→Fin d→R) (F : Fin h→Fin d→R)
    (u : Fin d→R) (mass : Fin b→R) (mp : ∀ i,0<mass i)
    (D : Nat→Fin h→Fin a→R)
    (ei : CoordinateIndependent (joinVectors E F))
    (aL : ∀ j,RealConverges (fun t=>coordinates (V t) (fun i=>if owner i=none then ref t i else 0) j) (u j))
    (eL : ∀ k j,RealConverges (fun t=>coordinates (V t) (fun i=>if owner i=some k then ref t i else 0) j) (E k j))
    (fL : ∀ k j,RealConverges (fun t=>coordinates (V t) (D t k) j) (F k j))
    (bound : ∀ k i,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (D t k i/ref t i)≤M)
    (balance : coordinates E mass=(fun j=> -(u j)))
    (rL : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (A t) K i j*ref t j/ref t i) 0) :
    ∃ J : Nat,∃ θ : Nat→Fin a→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*zeroSelfDeficit (A (t+J)) K i j*θ t j/θ t i) 0) ∧
      (∀ t i,dot (joinVectors E F i) (coordinates (V (t+J)) (θ t))=0) := by
  obtain ⟨J,raw,pos,ratio,orth,_⟩ := moving_many_centered_groups_balance V owner ref rp E F u mass mp D ei aL eL fL bound balance
  let total t := finSum (raw t)
  have totp t : 0<total t := by
    have h := finite_sum_entry_le (raw t) (fun i=>le_of_lt (pos t i)) ix
    have p := pos t ix
    grind only
  let lam := fun t=>(1:R)/total t
  let θ := fun t i=>lam t*raw t i
  have lp t : 0<lam t := inverse_positive_of_positive _ (totp t)
  let q t i := raw t i/ref (t+J) i
  have cPos i : 0<(owner i).elim 1 mass := by
    cases h : owner i with
    | none => exact (show (0:R)<1 by grind only)
    | some k => exact mp k
  have rr i j : RealConverges (fun t=>q t j*(1/q t i)) (((owner j).elim 1 mass)*(1/((owner i).elim 1 mass))) :=
    limit_mul _ _ _ _ (ratio j) (convergent_inverse_of_positive_limit _ _ (cPos i) (ratio i))
  have eq i j t : s (t+J)*s (t+J)*zeroSelfDeficit (A (t+J)) K i j*θ t j/θ t i=
      (s (t+J)*s (t+J)*zeroSelfDeficit (A (t+J)) K i j*ref (t+J) j/ref (t+J) i)*
        (q t j*(1/q t i)) := by
    let k := s (t+J)*s (t+J)*zeroSelfDeficit (A (t+J)) K i j
    change k*(lam t*raw t j)/(lam t*raw t i)=k*ref (t+J) j/ref (t+J) i*(q t j*(1/q t i))
    have rn v : ref (t+J) v≠0 := by have p:=rp (t+J) v;grind only
    have qt v : 0<q t v := (dual_positive_quantities_nonzero _ _ (pos t v) (rp (t+J) v)).2.2.2
    have qi : q t i≠0 := by have p:=qt i;grind only
    have l : lam t*raw t i≠0 := by have p:=mul_pos (lp t) (pos t i);grind only
    have d := div_mul_cancel (a:=k*(lam t*raw t j)) l
    have d' := div_mul_cancel (a:=(1:R)) l
    have a := div_mul_cancel (a:=raw t i) (rn i)
    have b := div_mul_cancel (a:=raw t j) (rn j)
    have c := div_mul_cancel (a:=k*ref (t+J) j) (rn i)
    have e := div_mul_cancel (a:=(1:R)) qi
    change q t i*ref (t+J) i=raw t i at a
    change q t j*ref (t+J) j=raw t j at b
    grind only
  refine ⟨J,θ,(fun t i=>mul_pos (lp t) (pos t i)),?_,?_,?_⟩
  · intro t
    change finSum (fun i=>lam t*raw t i)=1
    rw [AwgnFieldProjection.finSum_scale]
    exact div_mul_cancel (a:=1) (show total t≠0 by have p:=totp t;grind only)
  · intro i j
    have m := limit_mul _ _ _ _ (convergence_after_common_tail _ _ (rL i j) J) (rr i j)
    simpa only [eq,AwgnFieldToolkit.zero_mul] using m
  · intro t i
    change dot (joinVectors E F i) (coordinates (V (t+J)) (fun i=>lam t*raw t i))=0
    rw [AwgnFieldProjection.coordinates_scale,dot_scale_right_real,orth t i,AwgnFieldToolkit.mul_zero]

end AwgnCompletion

open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
