import AWGNPhysicalPairedRetuneFromActualRates
import AWGNHistoricalTwoCenteredConvexBalance
import AWGNRetunedMergeInheritsActualRates
import AWGNThreeBlockRelativeRatioLimit
import AWGNNestedCompactGaugeGap

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 32000000 in
theorem historical_two_centered_fine_entry_rates {a b c d h : Nat}
    (E : Fin h→Fin d→R) (A : Nat→Fin a→Fin d→R) (B : Nat→Fin (b+1)→Fin d→R)
    (α : Nat→Fin a→R) (Cal : Nat→Fin h→Fin a→R) (β IB : Nat→Fin (b+1)→R)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i)
    (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (w u : Nat→R) (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (vB : Fin (b+1)→Fin d→R)
    (Y : Nat→Fin (c+1)→Fin d→R) (δ IC : Nat→Fin (c+1)→R) (y : Nat→R) (yp : ∀ t,0<y t)
    (dp : ∀ t i,0<δ t i) (dm : ∀ t,finSum (δ t)=1) (vC : Fin (c+1)→Fin d→R)
    (xA xB xY : Fin d→R) (r₀ h₀ : R) (r₀p : 0<r₀) (h₀p : 0<h₀)
    (YL : ∀ j,RealConverges (fun t=>y t*coordinates (Y t) (δ t) j) (xY j))
    (NC : ∀ i,RealConverges (fun t=>IC t i/y t) 0)
    (FC : ∀ i,RealConverges (fun t=>IC t i/(y t*δ t i)) 0)
    (LC : ∀ i j,RealConverges (fun t=>IC t i*Y t i j) (vC i j))
    (opp : ∀ j,xA j+r₀*xB j+h₀*xY j=0)
    (ind : CoordinateIndependent (joinVectors E (Fin.cases xB
      (Fin.cases xY (joinVectors (fun i : Fin b=>vB i.succ) (fun i : Fin c=>vC i.succ))))))
    (g : Nat→R) (gp : ∀ t,0<g t) (gap : RealConverges (fun t=>g t/w t) 0)
    (room : ∀ j i,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (Cal t j i/(g t*α t i))≤C)
    (EL : ∀ i j,RealConverges (fun t=>coordinates (A t) (Cal t i) j) (E i j))
    (NB : ∀ i,RealConverges (fun t=>IB t i/u t) 0)
    (FB : ∀ i,RealConverges (fun t=>IB t i/(u t*β t i)) 0)
    (LB : ∀ i j,RealConverges (fun t=>IB t i*B t i j) (vB i j))
    (MA : ∀ j,RealConverges (fun t=>w t*coordinates (A t) (α t) j) (xA j))
    (MB : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (xB j))  
    (AA : Nat→Fin a→Fin d→R) (BB : Nat→Fin (b+1)→Fin d→R) (CC : Nat→Fin (c+1)→Fin d→R)
    (s : Nat→R) (K LAB LAC LBC : R)
    (ra : ∀ i,RealConverges (fun t=>s t/(g t*α t i)) 0)
    (rb : ∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0)
    (rc : ∀ i,RealConverges (fun t=>s t/(y t*δ t i)) 0)
    (capA : ∀ t i j,i≠j→dot (AA t i) (AA t j)≤K)
    (capB : ∀ t i j,i≠j→dot (BB t i) (BB t j)≤K)
    (capC : ∀ t i j,i≠j→dot (CC t i) (CC t j)≤K)
    (capAB : ∀ t i j,dot (AA t i) (BB t j)≤K)
    (capAC : ∀ t i j,dot (AA t i) (CC t j)≤K)
    (capBC : ∀ t i j,dot (BB t i) (CC t j)≤K)
    (ea : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (AA t) K i j*α t j/α t i) 0)
    (eb : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (BB t) K i j*β t j/β t i) 0)
    (ec : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (CC t) K i j*δ t j/δ t i) 0)
    (lAB : RealConverges (fun t=>w t*u t*(K-dot (coordinates (AA t) (α t)) (coordinates (BB t) (β t)))) LAB)
    (lAC : RealConverges (fun t=>w t*y t*(K-dot (coordinates (AA t) (α t)) (coordinates (CC t) (δ t)))) LAC)
    (lBC : RealConverges (fun t=>u t*y t*(K-dot (coordinates (BB t) (β t)) (coordinates (CC t) (δ t)))) LBC) :
    ∃ J : Nat,∃ θ : Nat→Fin ((a+(b+1))+(c+1))→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*
        zeroSelfDeficit (entryJoin3 (AA (t+J)) (BB (t+J)) (CC (t+J))) K i j*θ t j/θ t i) 0) ∧
      ∀ t i,dot (joinVectors E (Fin.cases xB (Fin.cases xY (joinVectors
        (fun i : Fin b=>vB i.succ) (fun i : Fin c=>vC i.succ)))) i)
        (coordinates (entryJoin3 (A (t+J)) (B (t+J)) (Y (t+J))) (θ t))=0 := by
  obtain ⟨J,A',B',C',lam,mu,nu,shares,rAB,rAC,mass,boxA,boxB,boxC,probe⟩ :=
    historical_two_centered_convex_balance E A B α Cal β IB ap bp am bm w u wp up vB Y δ IC y yp dp dm vC
      xA xB xY r₀ h₀ r₀p h₀p YL NC FC LC opp ind g gp gap room EL NB FB LB MA MB
  let Sh := fun (x : Nat→R) (c : R) (H : RealConverges x c)=>convergence_after_common_tail x c H J
  let st := fun t=>s (t+J)
  let F := fun t=>AA (t+J)
  let H := fun t=>BB (t+J)
  let L := fun t=>CC (t+J)
  have roomA i := nested_fine_room_product s g w (fun t=>α t i) gp wp (fun t=>ap t i) (ra i) gap
  have rBC := ratio_limit_of_two_relative_limits (fun t=>w (t+J)) (fun t=>u (t+J)) (fun t=>y (t+J)) lam mu nu
    (fun t=>wp _) (fun t=>up _) (fun t=>yp _) (fun t=>(shares t).1) (fun t=>(shares t).2.1) r₀ h₀ r₀p rAB rAC
  have cBC := (dual_positive_quantities_nonzero _ _ h₀p r₀p).2.2.2
  have AB := retuned_merge_inherits_actual_entry_rates F H (fun t=>α (t+J)) A' (fun t=>β (t+J)) B'
    st (fun t=>w (t+J)) (fun t=>u (t+J)) lam mu K r₀ LAB r₀p
    (fun _=>wp _) (fun _=>up _) (fun t=>(shares t).1) (fun t=>(shares t).2.1)
    (fun t=>ap _) (fun t=>bp _) (fun t i=>(boxA t i).1) (fun t i=>(boxB t i).1)
    (fun t=>am _) (fun t=>bm _) (fun t i=>(boxA t i).2) (fun t i=>(boxB t i).2)
    (fun t=>capA _) (fun t=>capB _) (fun t=>capAB _)
    (fun i j=>Sh _ _ (ea i j)) (fun i j=>Sh _ _ (eb i j))
    (fun i=>Sh _ _ (roomA i)) (fun i=>Sh _ _ (rb i)) rAB (Sh _ _ lAB)
  have AC := retuned_merge_inherits_actual_entry_rates F L (fun t=>α (t+J)) A' (fun t=>δ (t+J)) C'
    st (fun t=>w (t+J)) (fun t=>y (t+J)) lam nu K h₀ LAC h₀p
    (fun _=>wp _) (fun _=>yp _) (fun t=>(shares t).1) (fun t=>(shares t).2.2.1)
    (fun t=>ap _) (fun t=>dp _) (fun t i=>(boxA t i).1) (fun t i=>(boxC t i).1)
    (fun t=>am _) (fun t=>dm _) (fun t i=>(boxA t i).2) (fun t i=>(boxC t i).2)
    (fun t=>capA _) (fun t=>capC _) (fun t=>capAC _)
    (fun i j=>Sh _ _ (ea i j)) (fun i j=>Sh _ _ (ec i j))
    (fun i=>Sh _ _ (roomA i)) (fun i=>Sh _ _ (rc i)) rAC (Sh _ _ lAC)
  have BC := retuned_merge_inherits_actual_entry_rates H L (fun t=>β (t+J)) B' (fun t=>δ (t+J)) C'
    st (fun t=>u (t+J)) (fun t=>y (t+J)) mu nu K (h₀/r₀) LBC cBC
    (fun _=>up _) (fun _=>yp _) (fun t=>(shares t).2.1) (fun t=>(shares t).2.2.1)
    (fun t=>bp _) (fun t=>dp _) (fun t i=>(boxB t i).1) (fun t i=>(boxC t i).1)
    (fun t=>bm _) (fun t=>dm _) (fun t i=>(boxB t i).2) (fun t i=>(boxC t i).2)
    (fun t=>capB _) (fun t=>capC _) (fun t=>capBC _)
    (fun i j=>Sh _ _ (eb i j)) (fun i j=>Sh _ _ (ec i j))
    (fun i=>Sh _ _ (rb i)) (fun i=>Sh _ _ (rc i)) rBC (Sh _ _ lBC)
  let θ := fun t=>entryJoin3 (A' t) (B' t) (C' t)
  have rate := three_block_entry_rates_from_pairwise st K F H L A' B' C' AB AC BC
  have tp t i : 0<θ t i := Fin.addCases (motive:=fun i=>0<θ t i)
    (Fin.addCases (motive:=fun i=>0<θ t (Fin.castAdd (c+1) i))
      (fun i=>by simpa only [θ,entryJoin3_left] using (boxA t i).1)
      (fun i=>by simpa only [θ,entryJoin3_middle] using (boxB t i).1))
    (fun i=>by simpa only [θ,entryJoin3_right] using (boxC t i).1) i
  have tm t : finSum (θ t)=1 := by
    unfold θ entryJoin3
    rw [AwgnFieldProjection.finSum_partition (m:=a+(b+1)) (k:=c+1),
      AwgnFieldProjection.finSum_partition (m:=a) (k:=b+1)]
    simp only [Fin.addCases_left,Fin.addCases_right]
    change finSum (A' t)+finSum (B' t)+finSum (C' t)=1
    rw [(mass t).1,(mass t).2.1,(mass t).2.2]
    exact (shares t).2.2.2
  refine ⟨J,θ,tp,tm,rate,?_⟩
  intro t i
  have eq : coordinates (entryJoin3 (A (t+J)) (B (t+J)) (Y (t+J))) (θ t)=
    (fun j=>coordinates (A (t+J)) (A' t) j+coordinates (B (t+J)) (B' t) j+
      coordinates (Y (t+J)) (C' t) j) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_partition (m:=a+(b+1)) (k:=c+1),
      AwgnFieldProjection.finSum_partition (m:=a) (k:=b+1)]
    simp only [θ,entryJoin3_left,entryJoin3_middle,entryJoin3_right]
  rw [eq]
  exact probe t i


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
