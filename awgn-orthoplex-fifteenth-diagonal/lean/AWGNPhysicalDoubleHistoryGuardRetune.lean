import AWGNDoubleHistoryGuardRetuneCore
import AWGNRetuneWithPairedGuardCoverCore
import AWGNThreeBlockRelativeRatioLimit
import AWGNMultistageRegularFullActivation

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (mul_pos le_of_lt div_mul_cancel mul_le_mul_of_nonneg_left)

set_option maxHeartbeats 24000000 in
theorem multistage_double_history_guard_exact_retune_from_actual_rates {a b h k d : Nat}
    (E : Fin h→Fin d→R) (F : Fin k→Fin d→R) (q e : Fin d→R)
    (EI : CoordinateIndependent (joinVectors (Fin.cases q (joinVectors E F)) (fun _ : Fin 1=>e)))
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin b→Fin d→R) (C : Nat→Fin 1→Fin d→R)
    (RA : Nat→Fin a→Fin d→R) (RB : Nat→Fin b→Fin d→R) (RC : Nat→Fin 1→Fin d→R)
    (s κ g u vv vg : Nat→R) (K : R) (cp' ep' LAB LAC LBC : R)
    (cp : 0<cp') (ep : 0<ep')
    (gp : ∀ t,0<g t) (κp : ∀ t,0<κ t) (up : ∀ t,0<u t) (vp : ∀ t,0<vv t) (vgp : ∀ t,0<vg t)
    (gap : RealConverges (fun t=>g t/κ t) 0)
    (gapB : RealConverges (fun t=>vv t/u t) 0)
    (α : Nat→Fin a→R) (β : Nat→Fin b→R) (D : Nat→Fin h→Fin a→R) (L : Nat→Fin k→Fin b→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (bp : ∀ t i,0<β t i) (bm : ∀ t,finSum (β t)=1)
    (room : ∀ j i,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (D t j i/(g t*α t i))≤M)
    (roomB : ∀ j i,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (L t j i/(vv t*β t i))≤M)
    (eL : ∀ i j,RealConverges (fun t=>coordinates (RA t) (D t i) j) (E i j))
    (qL : ∀ j,RealConverges (fun t=>u t*coordinates (RB t) (β t) j) (q j))
    (vL : ∀ i j,RealConverges (fun t=>coordinates (RB t) (L t i) j) (F i j))
    (gL : ∀ j,RealConverges (fun t=>vg t*RC t 0 j) (e j))
    (xL : ∀ j,RealConverges (fun t=>κ t*coordinates (RA t) (α t) j) (-(cp'*q j+ep'*e j)))
    (ra : ∀ i,RealConverges (fun t=>s t/(g t*α t i)) 0)
    (rb : ∀ i,RealConverges (fun t=>s t/(vv t*β t i)) 0)
    (rc : RealConverges (fun t=>s t/vg t) 0)
    (capA : ∀ t i j,i≠j→dot (A t i) (A t j)≤K)
    (capB : ∀ t i j,i≠j→dot (B t i) (B t j)≤K)
    (capAB : ∀ t i j,dot (A t i) (B t j)≤K)
    (capAC : ∀ t i j,dot (A t i) (C t j)≤K)
    (capBC : ∀ t i j,dot (B t i) (C t j)≤K)
    (ea : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (A t) K i j*α t j/α t i) 0)
    (eb : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (B t) K i j*β t j/β t i) 0)
    (lAB : RealConverges (fun t=>κ t*u t*(K-dot (coordinates (A t) (α t)) (coordinates (B t) (β t)))) LAB)
    (lAC : RealConverges (fun t=>κ t*vg t*(K-dot (coordinates (A t) (α t)) (C t 0))) LAC)
    (lBC : RealConverges (fun t=>u t*vg t*(K-dot (coordinates (B t) (β t)) (C t 0))) LBC) :
    ∃ J : Nat,∃ θ : Nat→Fin ((a+b)+1)→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*
        zeroSelfDeficit (entryJoin3 (A (t+J)) (B (t+J)) (C (t+J))) K i j*θ t j/θ t i) 0) ∧
      ∀ t i,dot (joinVectors (Fin.cases q (joinVectors E F)) (fun _ : Fin 1=>e) i)
        (coordinates (entryJoin3 (RA (t+J)) (RB (t+J)) (RC (t+J))) (θ t))=0 := by
  obtain ⟨J,aa,bb,μ,ν,ac,mp,mL,bc,np,nL,orth,_⟩ :=
    moving_double_history_guard_retune E F q e EI RA RB (fun t=>RC t 0) vg vgp α β D L κ u g vv
      κp up gp vp ap bp gap gapB room roomB eL vL cp' ep' cp ep gL xL qL
  let Sh := fun (a : Nat→R) (c : R) (P : RealConverges a c)=>convergence_after_common_tail a c P J
  let raw : Nat→Fin ((a+b)+1)→R := fun t=>entryJoin3 (aa t) (bb t) (fun _=>ν t)
  let total := fun t=>finSum (raw t)
  let lam := fun t=>(1:R)/total t
  let m := fun t=>lam t*μ t
  let n := fun t=>lam t*ν t
  let old := fun t i=>lam t*aa t i
  let pair := fun t i=>lam t*bb t i
  let fresh := fun t (_ : Fin 1)=>n t
  let θ := fun t=>entryJoin3 (old t) (pair t) (fresh t)
  have rawp t i : 0<raw t i := by
    refine Fin.addCases (motive:=fun i=>0<raw t i) ?_ ?_ i
    · intro i
      exact Fin.addCases (motive:=fun i=>0<raw t (Fin.castAdd 1 i))
        (fun j=>by simpa only [raw,entryJoin3_left] using (ac t j).1)
        (fun j=>by simpa only [raw,entryJoin3_middle] using (bc t j).1) i
    · intro j;simpa only [raw,entryJoin3_right] using np t
  have tp t : 0<total t := by
    have H := finite_sum_entry_le (raw t) (fun i=>le_of_lt (rawp t i)) (Fin.natAdd (a+b) (0:Fin 1))
    have T := rawp t (Fin.natAdd (a+b) (0:Fin 1))
    change _≤total t at H
    grind only
  have lp t : 0<lam t := inverse_positive_of_positive _ (tp t)
  have mop t : 0<m t := mul_pos (lp t) (mp t)
  have nop t : 0<n t := mul_pos (lp t) (np t)
  have op t i : 0<old t i := mul_pos (lp t) (ac t i).1
  have pp t i : 0<pair t i := mul_pos (lp t) (bc t i).1
  have θeq t : θ t=(fun i=>lam t*raw t i) := by
    funext i
    refine Fin.addCases (motive:=fun i=>θ t i=lam t*raw t i) ?_ ?_ i
    · intro i
      exact Fin.addCases (motive:=fun i=>θ t (Fin.castAdd 1 i)=lam t*raw t (Fin.castAdd 1 i))
        (fun j=>by simp only [θ,raw,entryJoin3_left,old])
        (fun j=>by simp only [θ,raw,entryJoin3_middle,pair]) i
    · intro i;simp only [θ,raw,entryJoin3_right,fresh,n]
  have θp t i : 0<θ t i := by rw [θeq];exact mul_pos (lp t) (rawp t i)
  have θm t : finSum (θ t)=1 := by
    rw [θeq,AwgnFieldProjection.finSum_scale]
    exact div_mul_cancel (a:=1) (show total t≠0 by have p:=tp t;grind only)
  have boxA t i : lam t*α (t+J) i≤2*old t i ∧ old t i≤2*(lam t*α (t+J) i) := by
    have H := mul_le_mul_of_nonneg_left (ac t i).2.1 (le_of_lt (lp t))
    have Q := mul_le_mul_of_nonneg_left (ac t i).2.2 (le_of_lt (lp t))
    unfold old
    exact ⟨by grind only,by grind only⟩
  have boxB t i : m t*β (t+J) i≤2*pair t i ∧ pair t i≤2*(m t*β (t+J) i) := by
    have H := mul_le_mul_of_nonneg_left (bc t i).2.1 (le_of_lt (lp t))
    have Q := mul_le_mul_of_nonneg_left (bc t i).2.2 (le_of_lt (lp t))
    unfold pair m
    exact ⟨by grind only,by grind only⟩
  have ratio1 t : m t/lam t=μ t := by
    have H := div_mul_cancel (a:=m t) (show lam t≠0 by have p:=lp t;grind only)
    have J := div_mul_cancel (a:=(1:R)) (show lam t≠0 by have p:=lp t;grind only)
    have V := congrArg (fun x:R=>x*(1/lam t)) H
    dsimp [m] at *
    grind only
  have ratio2 t : n t/lam t=ν t := by
    have H := div_mul_cancel (a:=n t) (show lam t≠0 by have p:=lp t;grind only)
    have J := div_mul_cancel (a:=(1:R)) (show lam t≠0 by have p:=lp t;grind only)
    have V := congrArg (fun x:R=>x*(1/lam t)) H
    dsimp [n] at *
    grind only
  have relAB : RealConverges (fun t=>κ (t+J)*(m t/lam t)/u (t+J)) cp' := by simpa only [ratio1] using mL
  have relAC : RealConverges (fun t=>κ (t+J)*(n t/lam t)/vg (t+J)) ep' := by simpa only [ratio2] using nL
  have relBC := ratio_limit_of_two_relative_limits (fun t=>κ (t+J)) (fun t=>u (t+J)) (fun t=>vg (t+J)) lam m n
    (fun t=>κp _) (fun t=>up _) (fun t=>vgp _) lp mop cp' ep' cp relAB relAC
  have ra' i := nested_fine_room_product s g κ (fun t=>α t i) gp κp (fun t=>ap t i) (ra i) gap
  have rb' i := nested_fine_room_product s vv u (fun t=>β t i) vp up (fun t=>bp t i) (rb i) gapB
  let SS := fun t=>s (t+J)
  let AA := fun t=>A (t+J)
  let BB := fun t=>B (t+J)
  let CC := fun t=>C (t+J)
  let one : Nat→Fin 1→R := fun _ _=>1
  have oneP t i : 0<one t i := by change (0:R)<1;grind only
  have oneM t : finSum (one t)=1 := by
    simp only [one,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have boxC t i : n t*one t i≤2*fresh t i ∧ fresh t i≤2*(n t*one t i) := by
    have p := nop t
    dsimp [one,fresh]
    exact ⟨by grind only,by grind only⟩
  have capC t (i j : Fin 1) (ne : i≠j) : dot (CC t i) (CC t j)≤K := False.elim (ne (Subsingleton.elim i j))
  have ec i j : RealConverges (fun t=>SS t*SS t*zeroSelfDeficit (CC t) K i j*one t j/one t i) 0 := by
    rw [Subsingleton.elim i j]
    have h t : SS t*SS t*zeroSelfDeficit (CC t) K j j*one t j/one t j=0 := by
      simp only [zeroSelfDeficit,ite_true,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_mul,awgn_div_zero_num _ (oneP t j)]
    simpa only [h] using limit_const (0:R)
  have rc' i : RealConverges (fun t=>SS t/(vg (t+J)*one t i)) 0 := by
    simpa only [SS,one,Lean.Grind.Semiring.mul_one] using Sh _ _ rc
  have CE t : coordinates (CC t) (one t)=CC t 0 := by
    funext j
    simp only [coordinates,one,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero,
      Lean.Grind.Semiring.one_mul]
  have AB := retuned_merge_inherits_actual_entry_rates AA BB (fun t=>α (t+J)) old (fun t=>β (t+J)) pair
    SS (fun t=>κ (t+J)) (fun t=>u (t+J)) lam m K cp' LAB cp (fun _=>κp _) (fun _=>up _) lp mop
    (fun _=>ap _) (fun _=>bp _) op pp (fun _=>am _) (fun _=>bm _) boxA boxB
    (fun _=>capA _) (fun _=>capB _) (fun _=>capAB _) (fun i j=>Sh _ _ (ea i j)) (fun i j=>Sh _ _ (eb i j))
    (fun i=>Sh _ _ (ra' i)) (fun i=>Sh _ _ (rb' i)) relAB (Sh _ _ lAB)
  have AC := retuned_merge_inherits_actual_entry_rates AA CC (fun t=>α (t+J)) old one fresh
    SS (fun t=>κ (t+J)) (fun t=>vg (t+J)) lam n K ep' LAC ep (fun _=>κp _) (fun _=>vgp _) lp nop
    (fun _=>ap _) oneP op (fun t _=>nop t) (fun _=>am _) oneM boxA boxC (fun _=>capA _) capC (fun _=>capAC _)
    (fun i j=>Sh _ _ (ea i j)) ec (fun i=>Sh _ _ (ra' i)) rc' relAC (by simpa only [CE,CC] using Sh _ _ lAC)
  have epc := (dual_positive_quantities_nonzero _ _ ep cp).2.2.2
  have BC := retuned_merge_inherits_actual_entry_rates BB CC (fun t=>β (t+J)) pair one fresh
    SS (fun t=>u (t+J)) (fun t=>vg (t+J)) m n K (ep'/cp') LBC epc (fun _=>up _) (fun _=>vgp _) mop nop
    (fun _=>bp _) oneP pp (fun t _=>nop t) (fun _=>bm _) oneM boxB boxC (fun _=>capB _) capC (fun _=>capBC _)
    (fun i j=>Sh _ _ (eb i j)) ec (fun i=>Sh _ _ (rb' i)) rc' relBC (by simpa only [CE,CC] using Sh _ _ lBC)
  have rate := three_block_entry_rates_from_pairwise SS K AA BB CC old pair fresh AB AC BC
  have eq t : coordinates (entryJoin3 (RA (t+J)) (RB (t+J)) (RC (t+J))) (θ t)=
    (fun j=>lam t*(coordinates (RA (t+J)) (aa t) j+coordinates (RB (t+J)) (bb t) j+ν t*RC (t+J) 0 j)) := by
    rw [θeq,AwgnFieldProjection.coordinates_scale]
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_partition (m:=a+b) (k:=1),AwgnFieldProjection.finSum_partition (m:=a) (k:=b)]
    simp only [raw,entryJoin3_left,entryJoin3_middle,entryJoin3_right,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  refine ⟨J,θ,θp,θm,rate,?_⟩
  intro t i
  rw [eq,dot_scale_right_real]
  have step : dot (joinVectors (Fin.cases q (joinVectors E F)) (fun _ : Fin 1=>e) i)
        (fun j=>coordinates (RA (t+J)) (aa t) j+coordinates (RB (t+J)) (bb t) j+ν t*RC (t+J) 0 j)=0 :=
    orth t i
  rw [step,AwgnFieldToolkit.mul_zero]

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
