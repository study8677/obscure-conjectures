import AWGNFourteenthAfterHeightEightDuoShape

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent)
open AwgnBisection (StrictSteps)


private def fourteenth_uncovered_labels (h q b : Nat) : Prop :=
  7≤h ∧ 2≤q ∧ h≤q+6 ∧ 2*q+b≤h ∧
  ¬(h=9 ∧ b=0) ∧ ¬(b=1 ∧ q+6=h) ∧ ¬(b=0 ∧ q+5=h) ∧
  ¬(h≤7 ∧ q=2 ∧ b=0) ∧ ¬(h≤7 ∧ q=2 ∧ b=1) ∧
  ¬(h=9 ∧ q=4 ∧ b=1) ∧ ¬(h=7 ∧ q=3 ∧ b=0) ∧
  ¬(h=8 ∧ q=4 ∧ b=0) ∧ ¬(h=8 ∧ q=3 ∧ b=1) ∧
  ¬(h=9 ∧ q=3 ∧ b=3) ∧ ¬(h=q+6 ∧ b=2) ∧
  ¬(h=8 ∧ q=3 ∧ b=2) ∧ ¬(h=7 ∧ q=3 ∧ b=1) ∧
  ¬(h=7 ∧ q=2 ∧ b=2) ∧ ¬(h=7 ∧ q=2 ∧ b=3) ∧ ¬(h=8 ∧ q=2)

local instance (h q b : Nat) : Decidable (fourteenth_uncovered_labels h q b) := by
  unfold fourteenth_uncovered_labels
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem fourteenth_labels_finite_empty : ∀ (h : Fin 10) (q : Fin 5) (b : Fin 7), ¬fourteenth_uncovered_labels h.val q.val b.val := by
  decide

private theorem fourteenth_small_label_bounds {a b d h q : Nat}
    (sz : a+d+b=6) (len : a+b+q=h) (min : 2*q+b≤h) (hi : h≤9) :
    q<5 ∧ b<7 ∧ h≤q+6 := by omega

set_option maxHeartbeats 1000000 in
theorem fourteenth_diagonal_ordered_tangent_energy_of_rank_seven {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (r+r+10)→Fin (r+12)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining7 : FourteenthRemainingSeven r K φ)
    : ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  apply fourteenth_diagonal_reduce_after_height_eight_duo_shape hr X T K hT ht hk hu cap φ hφ0 hφ1 (remaining7:=remaining7)
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg h f hl hi key ω v σ ss B P dep shape
    free op ev guard pure four seven eight guarded h9 fullRank opposed triple repeated disjoint twoGuard loneGuard pairTriangle twoPair duo yl
  have bm := B.multi
  have bc := B.min_count
  have bt := B.height_count
  have bz := B.size
  obtain ⟨not9bare,not1full,notBareLine⟩ := shape
  obtain ⟨qbound,bbound,close⟩ := fourteenth_small_label_bounds bz bt bc hi
  exact (fourteenth_labels_finite_empty ⟨h,Nat.lt_succ_of_le hi⟩ ⟨B.q,qbound⟩ ⟨B.b,bbound⟩
    ⟨hl,bm,close,bc,not9bare,not1full,notBareLine,free,guard,four,seven,eight,guarded,h9,
      fullRank,twoGuard,loneGuard,pairTriangle,twoPair,duo⟩).elim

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
