import AWGNRetuneWithPairedGuardFamilyCore
import AWGNGuardFamilyEntryRates
import AWGNMultistageRegularFullActivation
import AWGNPhysicalPairedHistoryFromActualRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (mul_pos le_of_lt div_mul_cancel mul_le_mul_of_nonneg_left)

set_option maxHeartbeats 24000000 in
theorem multistage_paired_guard_family_calibrated_retune_from_actual_rates {a h b d : Nat}
    (E : Fin h→Fin d→R) (q v : Fin d→R) (e : Fin b→Fin d→R)
    (EI : CoordinateIndependent (joinVectors E (joinVectors (Fin.cases q (fun _ : Fin 1=>v)) e)))
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin 2→Fin d→R) (C : Nat→Fin b→Fin d→R)
    (RA : Nat→Fin a→Fin d→R) (RB : Nat→Fin 2→Fin d→R) (RC : Nat→Fin b→Fin d→R)
    (s κ g u I : Nat→R) (vg : Nat→Fin b→R) (K : R) (cp' LAB : R) (ep' LAC LBC : Fin b→R) (LCC : Fin b→Fin b→R)
    (cp : 0<cp') (ep : ∀ k,0<ep' k) (sp : ∀ t,0<s t)
    (gp : ∀ t,0<g t) (κp : ∀ t,0<κ t) (up : ∀ t,0<u t) (Ip : ∀ t,0<I t) (vgp : ∀ t k,0<vg t k)
    (gap : RealConverges (fun t=>g t/κ t) 0)
    (α : Nat→Fin a→R) (β : Nat→Fin 2→R) (D : Nat→Fin h→Fin a→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (bp : ∀ t i,0<β t i) (bm : ∀ t,finSum (β t)=1)
    (room : ∀ j i,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (D t j i/(g t*α t i))≤M)
    (eL : ∀ i j,RealConverges (fun t=>coordinates (RA t) (D t i) j) (E i j))
    (qL : ∀ j,RealConverges (fun t=>u t*coordinates (RB t) (β t) j) (q j))
    (vL : ∀ j,RealConverges (fun t=>I t*RB t 1 j) (v j))
    (gL : ∀ k j,RealConverges (fun t=>vg t k*RC t k j) (e k j))
    (xL : ∀ j,RealConverges (fun t=>κ t*coordinates (RA t) (α t) j) (-(cp'*q j+coordinates e ep' j)))
    (fine : RealConverges (fun t=>I t/(u t*β t 1)) 0)
    (ra : ∀ i,RealConverges (fun t=>s t/(g t*α t i)) 0)
    (rb : ∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0)
    (rc : ∀ k,RealConverges (fun t=>s t/vg t k) 0)
    (capA : ∀ t i j,i≠j→dot (A t i) (A t j)≤K)
    (capB : ∀ t i j,i≠j→dot (B t i) (B t j)≤K)
    (capAB : ∀ t i j,dot (A t i) (B t j)≤K)
    (capAC : ∀ t i j,dot (A t i) (C t j)≤K)
    (capBC : ∀ t i j,dot (B t i) (C t j)≤K)
    (capCC : ∀ t i j,i≠j→dot (C t i) (C t j)≤K)
    (ea : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (A t) K i j*α t j/α t i) 0)
    (eb : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (B t) K i j*β t j/β t i) 0)
    (lAB : RealConverges (fun t=>κ t*u t*(K-dot (coordinates (A t) (α t)) (coordinates (B t) (β t)))) LAB)
    (lAC : ∀ k,RealConverges (fun t=>κ t*vg t k*(K-dot (coordinates (A t) (α t)) (C t k))) (LAC k))
    (lBC : ∀ k,RealConverges (fun t=>u t*vg t k*(K-dot (coordinates (B t) (β t)) (C t k))) (LBC k))
    (lCC : ∀ k j,k≠j→RealConverges (fun t=>vg t k*vg t j*(K-dot (C t k) (C t j))) (LCC k j)) :
    ∃ J : Nat,∃ θ : Nat→Fin ((a+2)+b)→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*
        zeroSelfDeficit (entryJoin3 (A (t+J)) (B (t+J)) (C (t+J))) K i j*θ t j/θ t i) 0) ∧
      (∀ t i,dot (joinVectors E (joinVectors (Fin.cases q (fun _ : Fin 1=>v)) e) i)
        (coordinates (entryJoin3 (RA (t+J)) (RB (t+J)) (RC (t+J))) (θ t))=0) ∧
      ∃ gh : Nat→R,∃ Cal : Nat→Fin (h+(2+b))→Fin ((a+2)+b)→R,
        (∀ t,0<gh t) ∧
        (∀ j,RealConverges (fun t=>gh t*coordinates (entryJoin3 (RA (t+J)) (RB (t+J)) (RC (t+J))) (θ t) j) 0) ∧
        (∀ i,RealConverges (fun t=>s (t+J)/(gh t*θ t i)) 0) ∧
        (∀ i j,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (Cal t i j/(gh t*θ t j))≤M) ∧
        ∀ i j,RealConverges (fun t=>coordinates (entryJoin3 (RA (t+J)) (RB (t+J)) (RC (t+J))) (Cal t i) j)
          (joinVectors E (joinVectors (Fin.cases q (fun _ : Fin 1=>v)) e) i j) := by
  obtain ⟨J,aa,bb,μ,ν,ac,mp,mL,bc,np,nL,eo,qo,vo,go,van⟩ :=
    moving_retune_with_paired_guard_family_core E q v e EI RA RB RC vg vgp α D κ g u I β
      κp gp up Ip ap bp eL qL vL gL cp' ep' cp ep xL fine gap room
  let Sh := fun (a : Nat→R) (c : R) (P : RealConverges a c)=>convergence_after_common_tail a c P J
  let raw : Nat→Fin ((a+2)+b)→R := fun t=>entryJoin3 (aa t) (bb t) (ν t)
  let total := fun t=>finSum (raw t)
  let lam := fun t=>(1:R)/total t
  let m := fun t=>lam t*μ t
  let n := fun t k=>lam t*ν t k
  let old := fun t i=>lam t*aa t i
  let pair := fun t i=>lam t*bb t i
  let fresh := n
  let θ := fun t=>entryJoin3 (old t) (pair t) (fresh t)
  have rawp t i : 0<raw t i := by
    refine Fin.addCases (motive:=fun i=>0<raw t i) ?_ ?_ i
    · intro i
      exact Fin.addCases (motive:=fun i=>0<raw t (Fin.castAdd b i))
        (fun j=>by simpa only [raw,entryJoin3_left] using (ac t j).1)
        (fun j=>by simpa only [raw,entryJoin3_middle] using (bc t j).1) i
    · intro j;simpa only [raw,entryJoin3_right] using np t j
  have tp t : 0<total t := by
    have H := finite_sum_entry_le (raw t) (fun i=>le_of_lt (rawp t i)) (Fin.castAdd b (Fin.natAdd a (0:Fin 2)))
    have T := rawp t (Fin.castAdd b (Fin.natAdd a (0:Fin 2)))
    change _≤total t at H
    grind only
  have lp t : 0<lam t := inverse_positive_of_positive _ (tp t)
  have mop t : 0<m t := mul_pos (lp t) (mp t)
  have nop t k : 0<n t k := mul_pos (lp t) (np t k)
  have op t i : 0<old t i := mul_pos (lp t) (ac t i).1
  have pp t i : 0<pair t i := mul_pos (lp t) (bc t i).1
  have θeq t : θ t=(fun i=>lam t*raw t i) := by
    funext i
    refine Fin.addCases (motive:=fun i=>θ t i=lam t*raw t i) ?_ ?_ i
    · intro i
      exact Fin.addCases (motive:=fun i=>θ t (Fin.castAdd b i)=lam t*raw t (Fin.castAdd b i))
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
  have ratio2 t k : n t k/lam t=ν t k := by
    have H := div_mul_cancel (a:=n t k) (show lam t≠0 by have p:=lp t;grind only)
    have J := div_mul_cancel (a:=(1:R)) (show lam t≠0 by have p:=lp t;grind only)
    have V := congrArg (fun x:R=>x*(1/lam t)) H
    dsimp [n] at *
    grind only
  have relAB : RealConverges (fun t=>κ (t+J)*(m t/lam t)/u (t+J)) cp' := by simpa only [ratio1] using mL
  have relAC k : RealConverges (fun t=>κ (t+J)*(n t k/lam t)/vg (t+J) k) (ep' k) := by simpa only [ratio2] using nL k
  have relBC k := ratio_limit_of_two_relative_limits (fun t=>κ (t+J)) (fun t=>u (t+J)) (fun t=>vg (t+J) k)
    lam m (fun t=>n t k) (fun t=>κp _) (fun t=>up _) (fun t=>vgp _ k) lp mop cp' (ep' k) cp relAB (relAC k)
  have relCC k j := ratio_limit_of_two_relative_limits (fun t=>κ (t+J)) (fun t=>vg (t+J) k) (fun t=>vg (t+J) j)
    lam (fun t=>n t k) (fun t=>n t j) (fun t=>κp _) (fun t=>vgp _ k) (fun t=>vgp _ j)
    lp (fun t=>nop t k) (ep' k) (ep' j) (ep k) (relAC k) (relAC j)
  have ra' i := nested_fine_room_product s g κ (fun t=>α t i) gp κp (fun t=>ap t i) (ra i) gap
  let SS := fun t=>s (t+J)
  let AA := fun t=>A (t+J)
  let BB := fun t=>B (t+J)
  let CC := fun k t (_ : Fin 1)=>C (t+J) k
  let one : Nat→Fin 1→R := fun _ _=>1
  have oneP t i : 0<one t i := by change (0:R)<1;grind only
  have oneM t : finSum (one t)=1 := by
    simp only [one,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  let fwt k : Nat→Fin 1→R := fun t _=>fresh t k
  have boxC k t i : n t k*one t i≤2*fwt k t i ∧ fwt k t i≤2*(n t k*one t i) := by
    have p := nop t k
    dsimp [one,fwt,fresh]
    exact ⟨by grind only,by grind only⟩
  have capC k t (i j : Fin 1) (ne : i≠j) : dot (CC k t i) (CC k t j)≤K := False.elim (ne (Subsingleton.elim i j))
  have ec k i j : RealConverges (fun t=>SS t*SS t*zeroSelfDeficit (CC k t) K i j*one t j/one t i) 0 := by
    rw [Subsingleton.elim i j]
    have h t : SS t*SS t*zeroSelfDeficit (CC k t) K j j*one t j/one t j=0 := by
      simp only [zeroSelfDeficit,ite_true,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_mul,awgn_div_zero_num _ (oneP t j)]
    simpa only [h] using limit_const (0:R)
  have rc' k i : RealConverges (fun t=>SS t/(vg (t+J) k*one t i)) 0 := by
    simpa only [SS,one,Lean.Grind.Semiring.mul_one] using Sh _ _ (rc k)
  have CE k t : coordinates (CC k t) (one t)=CC k t 0 := by
    funext j
    simp only [coordinates,one,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero,
      Lean.Grind.Semiring.one_mul]
  have AB := retuned_merge_inherits_actual_entry_rates AA BB (fun t=>α (t+J)) old (fun t=>β (t+J)) pair
    SS (fun t=>κ (t+J)) (fun t=>u (t+J)) lam m K cp' LAB cp (fun _=>κp _) (fun _=>up _) lp mop
    (fun _=>ap _) (fun _=>bp _) op pp (fun _=>am _) (fun _=>bm _) boxA boxB
    (fun _=>capA _) (fun _=>capB _) (fun _=>capAB _) (fun i j=>Sh _ _ (ea i j)) (fun i j=>Sh _ _ (eb i j))
    (fun i=>Sh _ _ (ra' i)) (fun i=>Sh _ _ (rb i)) relAB (Sh _ _ lAB)
  have AC k := retuned_merge_inherits_actual_entry_rates AA (CC k) (fun t=>α (t+J)) old one (fwt k)
    SS (fun t=>κ (t+J)) (fun t=>vg (t+J) k) lam (fun t=>n t k) K (ep' k) (LAC k) (ep k)
    (fun _=>κp _) (fun _=>vgp _ k) lp (fun t=>nop t k)
    (fun _=>ap _) oneP op (fun t _=>nop t k) (fun _=>am _) oneM boxA (boxC k) (fun _=>capA _) (capC k)
    (fun _ i _=>capAC _ i k) (fun i j=>Sh _ _ (ea i j)) (ec k) (fun i=>Sh _ _ (ra' i)) (rc' k)
    (relAC k) (by simpa only [CE,CC] using Sh _ _ (lAC k))
  have epc k := (dual_positive_quantities_nonzero _ _ (ep k) cp).2.2.2
  have BC k := retuned_merge_inherits_actual_entry_rates BB (CC k) (fun t=>β (t+J)) pair one (fwt k)
    SS (fun t=>u (t+J)) (fun t=>vg (t+J) k) m (fun t=>n t k) K (ep' k/cp') (LBC k) (epc k)
    (fun _=>up _) (fun _=>vgp _ k) mop (fun t=>nop t k)
    (fun _=>bp _) oneP pp (fun t _=>nop t k) (fun _=>bm _) oneM boxB (boxC k) (fun _=>capB _) (capC k)
    (fun _ i _=>capBC _ i k) (fun i j=>Sh _ _ (eb i j)) (ec k) (fun i=>Sh _ _ (rb i)) (rc' k)
    (relBC k) (by simpa only [CE,CC] using Sh _ _ (lBC k))
  have CCr k j (ne : k≠j) := retuned_merge_inherits_actual_entry_rates (CC k) (CC j) one (fwt k) one (fwt j)
    SS (fun t=>vg (t+J) k) (fun t=>vg (t+J) j) (fun t=>n t k) (fun t=>n t j) K (ep' j/ep' k) (LCC k j)
    (dual_positive_quantities_nonzero _ _ (ep j) (ep k)).2.2.2 (fun _=>vgp _ k) (fun _=>vgp _ j)
    (fun t=>nop t k) (fun t=>nop t j) oneP oneP (fun t _=>nop t k) (fun t _=>nop t j)
    oneM oneM (boxC k) (boxC j) (capC k) (capC j) (fun _ _ _=>capCC _ k j ne)
    (ec k) (ec j) (rc' k) (rc' j) (relCC k j) (by simpa only [CE,CC] using Sh _ _ (lCC k j ne))
  have ar (i j : Fin a) : RealConverges (fun t=>SS t*SS t*zeroSelfDeficit (AA t) K i j*old t j/old t i) 0 := by
    have E t : zeroSelfDeficit (Fin.addCases (motive:=fun _=>Fin d→R) (AA t) (BB t)) K
        (Fin.castAdd 2 i) (Fin.castAdd 2 j)=zeroSelfDeficit (AA t) K i j := by
      by_cases h : i=j
      · subst j;simp [zeroSelfDeficit]
      · have ne : Fin.castAdd 2 i≠Fin.castAdd 2 j := fun e=>h (Fin.ext (congrArg (fun q : Fin (a+2)=>q.val) e))
        simp only [zeroSelfDeficit,h,ne,ite_false,Fin.addCases_left]
    simpa only [E,Fin.addCases_left] using AB (Fin.castAdd 2 i) (Fin.castAdd 2 j)
  have br (i j : Fin 2) : RealConverges (fun t=>SS t*SS t*zeroSelfDeficit (BB t) K i j*pair t j/pair t i) 0 := by
    have E t : zeroSelfDeficit (Fin.addCases (motive:=fun _=>Fin d→R) (AA t) (BB t)) K
        (Fin.natAdd a i) (Fin.natAdd a j)=zeroSelfDeficit (BB t) K i j := by
      by_cases h : i=j
      · subst j;simp [zeroSelfDeficit]
      · have ne : Fin.natAdd a i≠Fin.natAdd a j := by
          intro e;apply h;apply Fin.ext
          have q := congrArg (fun q : Fin (a+2)=>q.val) e
          simp only [Fin.val_natAdd] at q
          omega
        simp only [zeroSelfDeficit,h,ne,ite_false,Fin.addCases_right]
    simpa only [E,Fin.addCases_right] using AB (Fin.natAdd a i) (Fin.natAdd a j)
  have afR := guard_family_entry_rates_from_singletons SS K AA (fun t=>C (t+J)) old fresh ar AC CCr
  have bfR := guard_family_entry_rates_from_singletons SS K BB (fun t=>C (t+J)) pair fresh br BC CCr
  have rate := three_block_entry_rates_from_pairwise SS K AA BB (fun t=>C (t+J)) old pair fresh AB afR bfR
  have eq t : coordinates (entryJoin3 (RA (t+J)) (RB (t+J)) (RC (t+J))) (θ t)=
    (fun j=>lam t*(coordinates (RA (t+J)) (aa t) j+coordinates (RB (t+J)) (bb t) j+coordinates (RC (t+J)) (ν t) j)) := by
    rw [θeq,AwgnFieldProjection.coordinates_scale]
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_partition (m:=a+2) (k:=b),AwgnFieldProjection.finSum_partition (m:=a) (k:=2)]
    simp only [raw,entryJoin3_left,entryJoin3_middle,entryJoin3_right]
  have probe : ∀ t i,dot (joinVectors E (joinVectors (Fin.cases q (fun _ : Fin 1=>v)) e) i)
        (coordinates (entryJoin3 (RA (t+J)) (RB (t+J)) (RC (t+J))) (θ t))=0 := by
    intro t i
    rw [eq,dot_scale_right_real]
    have h : dot (joinVectors E (joinVectors (Fin.cases q (fun _ : Fin 1=>v)) e) i)
        (fun j=>coordinates (RA (t+J)) (aa t) j+coordinates (RB (t+J)) (bb t) j+coordinates (RC (t+J)) (ν t) j)=0 := by
      refine Fin.addCases (motive:=fun i=>dot (joinVectors E (joinVectors (Fin.cases q (fun _ : Fin 1=>v)) e) i)
        (fun j=>coordinates (RA (t+J)) (aa t) j+coordinates (RB (t+J)) (bb t) j+coordinates (RC (t+J)) (ν t) j)=0) ?_ ?_ i
      · intro i;simpa only [joinVectors,Fin.addCases_left] using eo t i
      · intro i
        simp only [joinVectors,Fin.addCases_right]
        refine Fin.addCases (motive:=fun i=>dot (Fin.addCases (motive:=fun _=>Fin d→R) (Fin.cases q (fun _ : Fin 1=>v)) e i) _=0) ?_ ?_ i
        · intro i
          simp only [Fin.addCases_left]
          exact Fin.cases (motive:=fun i=>dot (Fin.cases q (fun _ : Fin 1=>v) i) _=0) (qo t) (fun _=>vo t) i
        · intro i;simpa only [Fin.addCases_right] using go t i
    rw [h,AwgnFieldToolkit.mul_zero]
  let gh := fun t=>κ (t+J)*total t
  have ghp t : 0<gh t := mul_pos (κp _) (tp t)
  have ge t i : gh t*θ t i=κ (t+J)*raw t i := by
    rw [θeq]
    have H := div_mul_cancel (a:=(1:R)) (show total t≠0 by have p:=tp t;grind only)
    change lam t*total t=1 at H
    dsimp only [gh]
    grind only
  have van' j : RealConverges (fun t=>gh t*coordinates (entryJoin3 (RA (t+J)) (RB (t+J)) (RC (t+J))) (θ t) j) 0 := by
    have T t : gh t*coordinates (entryJoin3 (RA (t+J)) (RB (t+J)) (RC (t+J))) (θ t) j=
        κ (t+J)*(coordinates (RA (t+J)) (aa t) j+coordinates (RB (t+J)) (bb t) j+coordinates (RC (t+J)) (ν t) j) := by
      rw [eq]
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
      (fun t=>by simpa only [Lean.Grind.Semiring.one_mul] using (ac t i).2.1) (by grind only) Aone (Sh _ _ (ra' i))
  have srB i : RealConverges (fun t=>s (t+J)/(κ (t+J)*bb t i)) 0 :=
    recycled_calibration_scaled_room (fun t=>s (t+J)) (fun t=>κ (t+J)) μ (fun t=>u (t+J))
      (fun t=>β (t+J) i) (fun t=>bb t i) cp' (fun t=>le_of_lt (sp _)) (fun t=>κp _) mp (fun t=>up _) (fun t=>bp _ _)
      (fun t=>(bc t i).1) (fun t=>(bc t i).2.1) cp mL (Sh _ _ (rb i))
  have srC k : RealConverges (fun t=>s (t+J)/(κ (t+J)*ν t k)) 0 := by
    have L := recycled_calibration_singleton_room (fun t=>s (t+J)) (fun t=>κ (t+J)) (fun t=>ν t k)
      (fun t=>vg (t+J) k) (ep' k) 0 (fun _=>κp _) (fun t=>np t k) (fun _=>vgp _ k) (ep k) (nL k) (Sh _ _ (rc k))
    simpa only [awgn_div_zero_num _ (ep k)] using L
  have sr i : RealConverges (fun t=>s (t+J)/(gh t*θ t i)) 0 := by
    simp only [ge]
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>s (t+J)/(κ (t+J)*raw t i)) 0) ?_ ?_ i
    · intro i
      exact Fin.addCases (motive:=fun i=>RealConverges (fun t=>s (t+J)/(κ (t+J)*raw t (Fin.castAdd b i))) 0)
        (fun j=>by simpa only [raw,entryJoin3_left] using srA j)
        (fun j=>by simpa only [raw,entryJoin3_middle] using srB j) i
    · intro i;simpa only [raw,entryJoin3_right] using srC i
  let Bcal : Nat→Fin 2→Fin 2→R := fun t=>Fin.cases (fun i=>u (t+J)*β (t+J) i)
    (fun _ i=>if i=1 then I (t+J) else 0)
  let Ccal : Nat→Fin b→Fin b→R := fun t k j=>if j=k then vg (t+J) k else 0
  let Arow := fun t i=>entryJoin3 (D (t+J) i) (fun _ : Fin 2=>(0:R)) (fun _ : Fin b=>0)
  let Brow := fun t i=>entryJoin3 (fun _ : Fin a=>(0:R)) (Bcal t i) (fun _ : Fin b=>0)
  let Crow := fun t i=>entryJoin3 (fun _ : Fin a=>(0:R)) (fun _ : Fin 2=>0) (Ccal t i)
  let Cal : Nat→Fin (h+(2+b))→Fin ((a+2)+b)→R := fun t=>Fin.addCases (Arow t)
    (Fin.addCases (motive:=fun _=>Fin ((a+2)+b)→R) (Brow t) (Crow t))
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
    apply regular_prior_pair_signed_room_compared X (fun t=>κ (t+J)) (fun t=>μ t*β (t+J) j) (fun t=>bb t j)
      (fun t=>κp _) (fun t=>mul_pos (mp t) (bp _ _)) (fun t=>(bc t j).1) (fun t=>(bc t j).2.1)
    -- Use the product u*β as the actual single denominator, whose
    -- calibrated ratio agrees with κ*μ/u after including β in the share.
    have ratio' t : κ (t+J)*(μ t*β (t+J) j)/(u (t+J)*β (t+J) j)=κ (t+J)*μ t/u (t+J) := by
      have P := mul_pos (up (t+J)) (bp (t+J) j)
      have A := div_mul_cancel (a:=κ (t+J)*(μ t*β (t+J) j)) (show u (t+J)*β (t+J) j≠0 by grind only)
      have B := div_mul_cancel (a:=κ (t+J)*μ t) (show u (t+J)≠0 by have H:=up (t+J);grind only)
      have C := div_mul_cancel (a:=(1:R)) (show u (t+J)*β (t+J) j≠0 by grind only)
      have eq : (κ (t+J)*(μ t*β (t+J) j)/(u (t+J)*β (t+J) j)-κ (t+J)*μ t/u (t+J))*
         (u (t+J)*β (t+J) j)=0 := by grind only
      have m := congrArg (fun x:R=>x*(1/(u (t+J)*β (t+J) j))) eq
      grind only
    exact absBound _ _ (recycled_calibration_singleton_room X (fun t=>κ (t+J)) (fun t=>μ t*β (t+J) j)
      (fun t=>u (t+J)*β (t+J) j) cp' P (fun t=>κp _) (fun t=>mul_pos (mp t) (bp _ _))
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
  have CG k : ∃ C:R,0≤C ∧ ∃ T,∀ t,T≤t→realAbs (vg (t+J) k/(κ (t+J)*ν t k))≤C := by
    apply absBound _ (1/ep' k)
    apply recycled_calibration_singleton_room (fun t=>vg (t+J) k) (fun t=>κ (t+J)) (fun t=>ν t k)
      (fun t=>vg (t+J) k) (ep' k) 1 (fun _=>κp _) (fun t=>np t k) (fun _=>vgp _ k) (ep k) (nL k)
    have E t : vg (t+J) k/vg (t+J) k=1 := by
      have p := vgp (t+J) k
      have h := div_mul_cancel (a:=(1:R)) (show vg (t+J) k≠0 by grind only)
      grind only
    simpa only [E] using limit_const 1
  let Bound := fun (x : Nat→R) i=>∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (x t/(κ (t+J)*raw t i))≤M
  have Ar i j : Bound (fun t=>Arow t i j) j := by
    refine Fin.addCases (motive:=fun j=>Bound (fun t=>Arow t i j) j) ?_ ?_ j
    · intro j
      refine Fin.addCases (motive:=fun j=>Bound (fun t=>Arow t i (Fin.castAdd b j)) (Fin.castAdd b j)) ?_ ?_ j
      · intro j;simpa only [Bound,Arow,raw,entryJoin3_left] using CRold i j
      · intro j;simpa only [Bound,Arow,entryJoin3_middle] using zRoom (Fin.castAdd b (Fin.natAdd a j))
    · intro j;simpa only [Bound,Arow,entryJoin3_right] using zRoom (Fin.natAdd (a+2) j)
  have Br i j : Bound (fun t=>Brow t i j) j := by
    refine Fin.addCases (motive:=fun j=>Bound (fun t=>Brow t i j) j) ?_ ?_ j
    · intro j
      refine Fin.addCases (motive:=fun j=>Bound (fun t=>Brow t i (Fin.castAdd b j)) (Fin.castAdd b j)) ?_ ?_ j
      · intro j;simpa only [Bound,Brow,entryJoin3_left] using zRoom (Fin.castAdd b (Fin.castAdd 2 j))
      · intro j
        refine Fin.cases (motive:=fun i=>Bound (fun t=>Brow t i (Fin.castAdd b (Fin.natAdd a j))) (Fin.castAdd b (Fin.natAdd a j))) ?_ ?_ i
        · simpa only [Bound,Brow,Bcal,raw,entryJoin3_middle,Fin.cases_zero] using CBmain j
        · intro i
          by_cases e : j=1
          · subst j;simpa only [Bound,Brow,Bcal,raw,entryJoin3_middle,Fin.cases_succ,ite_true] using
              CRnew (fun t=>I (t+J)) 1 0 (Sh _ _ fine)
          · simpa only [Bound,Brow,Bcal,entryJoin3_middle,Fin.cases_succ,e,ite_false] using zRoom (Fin.castAdd b (Fin.natAdd a j))
    · intro j;simpa only [Bound,Brow,entryJoin3_right] using zRoom (Fin.natAdd (a+2) j)
  have Cr i j : Bound (fun t=>Crow t i j) j := by
    refine Fin.addCases (motive:=fun j=>Bound (fun t=>Crow t i j) j) ?_ ?_ j
    · intro j
      refine Fin.addCases (motive:=fun j=>Bound (fun t=>Crow t i (Fin.castAdd b j)) (Fin.castAdd b j)) ?_ ?_ j
      · intro j;simpa only [Bound,Crow,entryJoin3_left] using zRoom (Fin.castAdd b (Fin.castAdd 2 j))
      · intro j;simpa only [Bound,Crow,entryJoin3_middle] using zRoom (Fin.castAdd b (Fin.natAdd a j))
    · intro j
      by_cases e : j=i
      · subst j;simpa only [Bound,Crow,Ccal,raw,entryJoin3_right,ite_true] using CG i
      · simpa only [Bound,Crow,Ccal,entryJoin3_right,e,ite_false] using zRoom (Fin.natAdd (a+2) j)
  have CR i j : ∃ C:R,0≤C ∧ ∃ T,∀ t,T≤t→realAbs (Cal t i j/(gh t*θ t j))≤C := by
    simp only [ge]
    refine Fin.addCases (motive:=fun i=>Bound (fun t=>Cal t i j) j) ?_ ?_ i
    · intro i;simpa only [Cal,Fin.addCases_left] using Ar i j
    · intro i
      refine Fin.addCases (motive:=fun i=>Bound (fun t=>Cal t (Fin.natAdd h i) j) j) ?_ ?_ i
      · intro i;simpa only [Cal,Fin.addCases_right,Fin.addCases_left] using Br i j
      · intro i;simpa only [Cal,Fin.addCases_right] using Cr i j
  let RR := fun t=>entryJoin3 (RA (t+J)) (RB (t+J)) (RC (t+J))
  let V : Fin 2→Fin d→R := Fin.cases q (fun _ : Fin 1=>v)
  have calA i j : RealConverges (fun t=>coordinates (RR t) (Arow t i) j) (E i j) := by
    have L t : coordinates (RR t) (Arow t i) j=coordinates (RA (t+J)) (D (t+J) i) j := by
      unfold coordinates
      rw [AwgnFieldProjection.finSum_partition (m:=a+2) (k:=b),AwgnFieldProjection.finSum_partition (m:=a) (k:=2)]
      simp only [RR,Arow,entryJoin3_left,entryJoin3_middle,entryJoin3_right,AwgnFieldToolkit.zero_mul,
        AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
    simpa only [L] using Sh _ _ (eL i j)
  have calB i j : RealConverges (fun t=>coordinates (RR t) (Brow t i) j) (V i j) := by
    have L t : coordinates (RR t) (Brow t i) j=coordinates (RB (t+J)) (Bcal t i) j := by
      unfold coordinates
      rw [AwgnFieldProjection.finSum_partition (m:=a+2) (k:=b),AwgnFieldProjection.finSum_partition (m:=a) (k:=2)]
      simp only [RR,Brow,entryJoin3_left,entryJoin3_middle,entryJoin3_right,AwgnFieldToolkit.zero_mul,
        AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero,AwgnFieldToolkit.zero_add]
    simp only [L]
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>coordinates (RB (t+J)) (Bcal t i) j) (V i j)) ?_ ?_ i
    · have L0 t : coordinates (RB (t+J)) (Bcal t 0) j=u (t+J)*coordinates (RB (t+J)) (β (t+J)) j := by
        unfold coordinates
        rw [←AwgnFieldProjection.finSum_scale]
        congr 1
        funext i
        dsimp [Bcal]
        grind only
      simpa only [L0,V,Fin.cases_zero] using Sh _ _ (qL j)
    · intro i
      have L1 t : coordinates (RB (t+J)) (Bcal t i.succ) j=I (t+J)*RB (t+J) 1 j := by
        rw [awgn_coordinates_two]
        simp only [Bcal,Fin.cases_succ,show (0:Fin 2)≠1 by decide,ite_false,ite_true,
          AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add]
      simpa only [L1,V,Fin.cases_succ] using Sh _ _ (vL j)
  have calC i j : RealConverges (fun t=>coordinates (RR t) (Crow t i) j) (e i j) := by
    have L t : coordinates (RR t) (Crow t i) j=vg (t+J) i*RC (t+J) i j := by
      unfold coordinates
      rw [AwgnFieldProjection.finSum_partition (m:=a+2) (k:=b),AwgnFieldProjection.finSum_partition (m:=a) (k:=2)]
      simp only [RR,Crow,entryJoin3_left,entryJoin3_middle,entryJoin3_right,AwgnFieldToolkit.zero_mul,
        AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
      have x : (fun k=>Ccal t i k*RC (t+J) k j)=(fun k=>if k=i then vg (t+J) i*RC (t+J) i j else 0) := by
        funext k
        by_cases h:k=i
        · subst k;simp only [Ccal,ite_true]
        · simp only [Ccal,h,ite_false,AwgnFieldToolkit.zero_mul]
      rw [x,AwgnFieldProjection.finSum_single]
    simpa only [L] using Sh _ _ (gL i j)
  have CL i j : RealConverges (fun t=>coordinates (RR t) (Cal t i) j) (joinVectors E (joinVectors V e) i j) := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>coordinates (RR t) (Cal t i) j) (joinVectors E (joinVectors V e) i j)) ?_ ?_ i
    · intro i;simpa only [Cal,joinVectors,Fin.addCases_left] using calA i j
    · intro i
      refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>coordinates (RR t) (Cal t (Fin.natAdd h i)) j)
        (joinVectors E (joinVectors V e) (Fin.natAdd h i) j)) ?_ ?_ i
      · intro i;simpa only [Cal,joinVectors,Fin.addCases_left,Fin.addCases_right] using calB i j
      · intro i;simpa only [Cal,joinVectors,Fin.addCases_right] using calC i j
  exact ⟨J,θ,θp,θm,rate,probe,gh,Cal,ghp,van',sr,CR,CL⟩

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
