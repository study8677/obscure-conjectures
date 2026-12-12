import AWGNManyCenteredGroupsFlatRates
import AWGNMultiscaleRowBudget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

set_option maxHeartbeats 11000000 in
theorem many_centered_group_calibrated_weights {a b h d : Nat}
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
    (rL : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (A t) K i j*ref t j/ref t i) 0)
    (room : ∀ i,RealConverges (fun t=>s t/ref t i) 0) :
    ∃ J : Nat,∃ θ : Nat→Fin a→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*zeroSelfDeficit (A (t+J)) K i j*θ t j/θ t i) 0) ∧
      (∀ t i,dot (joinVectors E F i) (coordinates (V (t+J)) (θ t))=0) ∧
      ∃ g : Nat→R,∃ Cal : Nat→Fin (b+h)→Fin a→R,
        (∀ t,0<g t) ∧
        (∀ j,RealConverges (fun t=>g t*coordinates (V (t+J)) (θ t) j) 0) ∧
        (∀ i,RealConverges (fun t=>s (t+J)/(g t*θ t i)) 0) ∧
        (∀ k j,RealConverges (fun t=>coordinates (V (t+J)) (Cal t k) j) (joinVectors E F k j)) ∧
        (∀ k i,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (Cal t k i/(g t*θ t i))≤M) := by
  obtain ⟨J,raw,pos,ratio,orth,van⟩ := moving_many_centered_groups_balance V owner ref rp E F u mass mp D ei aL eL fL bound balance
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
  have den t i : total t*θ t i=raw t i := by
    have N : total t≠0 := by have p:=totp t;grind only
    have E := div_mul_cancel (a:=(1:R)) N
    change lam t*total t=1 at E
    change total t*(lam t*raw t i)=raw t i
    grind only
  let Mark := fun t k i=>if owner i=some k then ref t i else 0
  let Cal := fun t=>joinVectors (Mark (t+J)) (D (t+J))
  have approx k j : RealConverges (fun t=>coordinates (V (t+J)) (Cal t k) j) (joinVectors E F k j) :=
    Fin.addCases (motive:=fun k=>RealConverges (fun t=>coordinates (V (t+J)) (Cal t k) j) (joinVectors E F k j))
      (fun k=>by simpa only [Cal,Mark,joinVectors,Fin.addCases_left] using convergence_after_common_tail _ _ (eL k j) J)
      (fun k=>by simpa only [Cal,joinVectors,Fin.addCases_right] using convergence_after_common_tail _ _ (fL k j) J) k
  have bounded k i : ∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (Cal t k i/ref (t+J) i)≤M := by
    refine Fin.addCases (motive:=fun k=>∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (Cal t k i/ref (t+J) i)≤M) ?_ ?_ k
    · intro l
      refine ⟨1,by grind only,0,fun t _=>?_⟩
      have rn : ref (t+J) i≠0 := by have p:=rp (t+J) i;grind only
      simp only [Cal,joinVectors,Fin.addCases_left,Mark]
      split
      · have H := div_mul_cancel (a:=ref (t+J) i) rn
        have H' := div_mul_cancel (a:=(1:R)) rn
        unfold realAbs
        split <;> grind only
      · have H := div_mul_cancel (a:=(0:R)) rn
        have H' := div_mul_cancel (a:=(1:R)) rn
        unfold realAbs
        split <;> grind only
    · intro l
      obtain ⟨M,m,N,H⟩ := bound l i
      exact ⟨M,m,N,fun t ht=>by simpa only [Cal,joinVectors,Fin.addCases_right] using H (t+J) (by omega)⟩
  have inverseRatio i : RealConverges (fun t=>1/q t i) (1/((owner i).elim 1 mass)) :=
    convergent_inverse_of_positive_limit _ _ (cPos i) (ratio i)
  have ratioMul (x : Nat→R) i t :
      (x t/ref (t+J) i)*(1/q t i)=x t/raw t i := by
    have rn : ref (t+J) i≠0 := by have p:=rp (t+J) i;grind only
    have pn : raw t i≠0 := by have p:=pos t i;grind only
    have qn : q t i≠0 := by
      have p := (dual_positive_quantities_nonzero _ _ (pos t i) (rp (t+J) i)).2.2.2
      change 0<q t i at p
      grind only
    have A := div_mul_cancel (a:=x t) rn
    have B := div_mul_cancel (a:=raw t i) rn
    have C := div_mul_cancel (a:=(1:R)) qn
    have D := div_mul_cancel (a:=x t) pn
    have E := div_mul_cancel (a:=(1:R)) pn
    change q t i*ref (t+J) i=raw t i at B
    grind only
  refine ⟨J,θ,(fun t i=>mul_pos (lp t) (pos t i)),?_,?_,?_,total,Cal,totp,?_,?_,approx,?_⟩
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
  · intro j
    have scale t : total t*coordinates (V (t+J)) (θ t) j=coordinates (V (t+J)) (raw t) j := by
      have z : (fun i=>total t*θ t i)=raw t := funext (den t)
      exact (congrFun (AwgnFieldProjection.coordinates_scale (V (t+J)) (total t) (θ t)) j).symm.trans (congrFun (congrArg (coordinates (V (t+J))) z) j)
    simpa only [scale] using van j
  · intro i
    have Z := limit_mul _ _ _ _ (convergence_after_common_tail _ _ (room i) J) (inverseRatio i)
    simpa only [AwgnFieldToolkit.zero_mul,ratioMul (fun t=>s (t+J)) i,den] using Z
  · intro k i
    obtain ⟨M,m,N,H⟩ := bounded k i
    obtain ⟨M',m',N',H'⟩ := eventual_bound _ _ (inverseRatio i)
    refine ⟨M*M',AwgnFieldToolkit.mul_nonneg m (le_of_lt m'),N+N',fun t ht=>?_⟩
    have ub : realAbs (1/q t i)≤M' := by
      have B := H' t (by omega)
      unfold realAbs
      split <;> grind only
    rw [den,←ratioMul (fun t=>Cal t k i) i t]
    exact abs_product_of_caps _ _ _ _ (H t (by omega)) ub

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
