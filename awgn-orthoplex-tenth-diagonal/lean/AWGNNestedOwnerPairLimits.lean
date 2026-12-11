import AWGNComparableOwnerEntryLimits
import AWGNSingletonDeficitUnitBudget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

structure OwnerCrossRateWitness (s ti tj gap : Nat→R) : Prop where
  data : ∃ ai aj wi wj li lj D : Nat→R,∃ d r : R,
    (∀ t,0<ai t ∧ 0<aj t ∧ 0<wi t ∧ 0<wj t ∧ 0<li t ∧ 0<lj t) ∧
    (∀ t,li t*ai t≤2*ti t) ∧ (∀ t,tj t≤2*(lj t*aj t)) ∧
    (∀ t,0≤D t ∧ (ai t*aj t)*gap t≤D t) ∧
    RealConverges (fun t=>wi t*wj t*D t) d ∧
    RealConverges (fun t=>wi t*(lj t/li t)/wj t) r ∧
    RealConverges (fun t=>s t/(wi t*ai t)) 0

theorem owner_cross_rate_witness_entry (s ti tj gap : Nat→R)
    (sp : ∀ t,0<s t) (tip : ∀ t,0<ti t) (tjp : ∀ t,0<tj t)
    (Z : OwnerCrossRateWitness s ti tj gap) (E : Nat→R) (C : R) (C0 : 0≤C)
    (e : ∀ t,realAbs (E t)≤C*(s t*s t)*gap t) :
    RealConverges (fun t=>realAbs (E t)*(tj t/s t)/(ti t/s t)) 0 := by
  obtain ⟨ai,aj,wi,wj,li,lj,D,d,r,Rp,lo,hi,G0,dl,rl,sr⟩ := Z.data
  exact scaled_distinct_owner_entries_vanish s li lj ai aj ti tj wi wj E D C d r sp
    (fun t=>(Rp t).2.2.2.2.1) (fun t=>(Rp t).2.2.2.2.2) (fun t=>(Rp t).1) tip tjp
    (fun t=>(Rp t).2.2.1) (fun t=>(Rp t).2.2.2.1) C0 (fun t=>(G0 t).1) lo hi
    (fun t=>by
      have X := mul_le_mul_of_nonneg_right (e t) (mul_nonneg (le_of_lt (Rp t).1) (le_of_lt (Rp t).2.1))
      have Y := mul_le_mul_of_nonneg_left (G0 t).2 (mul_nonneg C0 (mul_nonneg (le_of_lt (sp t)) (le_of_lt (sp t))))
      grind only) dl rl sr

set_option maxHeartbeats 2300000 in
theorem nested_owner_ordered_entry_limits {a b : Nat}
    (g : Fin a→Fin b) (s : Nat→R) (θ T N α : Nat→Fin a→R)
    (w lam L P : Nat→Fin b→R) (gap : Nat→Fin a→Fin a→R)
    (sp : ∀ t,0<s t) (θp : ∀ t i,0<θ t i) (Tp : ∀ t i,0<T t i)
    (bounds : ∀ t i,T t i≤2*θ t i ∧ θ t i≤2*T t i)
    (ap : ∀ t i,0<α t i) (wp : ∀ t i,0<w t i) (lp : ∀ t i,0<lam t i)
    (N0 : ∀ t i,0≤N t i) (L0 : ∀ t i,0≤L t i)
    (box : ∀ t i,lam t (g i)*α t i≤2*T t i ∧ T t i≤2*(lam t (g i)*α t i))
    (nL : ∀ t i,N t i≤L t (g i)*α t i) (nP : ∀ t i,α t i*N t i≤P t (g i))
    (small : ∀ i,RealConverges (fun t=>s t*s t*L t i*P t i) 0)
    (smallL : ∀ i,RealConverges (fun t=>s t*s t*L t i) 0)
    (room : ∀ i,RealConverges (fun t=>s t/w t i) 0)
    (mass : ∀ i,RealConverges (fun t=>w t i/lam t i) 0)
    (cross : ∀ i j,g i≠g j→OwnerCrossRateWitness s (fun t=>T t i) (fun t=>T t j) (fun t=>gap t i j)) :
    (∀ i j (E : Nat→R) (C : R),0≤C→
      (∀ t,realAbs (E t)≤C*(s t*s t)*N t i*N t j)→
      (i≠j→∀ t,realAbs (E t)≤C*(s t*s t)*gap t i j)→
      RealConverges (fun t=>realAbs (E t)*(θ t j/s t)/(θ t i/s t)) 0) ∧
    (∀ i (E : Nat→R) (C : R),0≤C→
      (∀ t,realAbs (E t)≤C*(s t*s t)*N t i)→
      RealConverges (fun t=>realAbs (E t)/(θ t i/s t)) 0) := by
  constructor
  · intro i j E C C0 coarse sharp
    apply scaled_owner_entry_compare_weights s _ _ (fun t=>T t i) (fun t=>T t j) E sp
      (fun t=>θp t i) (fun t=>θp t j) (fun t=>Tp t i) (fun t=>Tp t j)
      (fun t=>(bounds t i).1) (fun t=>(bounds t j).2)
    by_cases h:g i=g j
    · exact scaled_same_owner_entries_vanish s (fun t=>lam t (g i)) (fun t=>α t i) (fun t=>α t j)
        (fun t=>T t i) (fun t=>T t j) (fun t=>N t i) (fun t=>N t j) (fun t=>L t (g i))
        (fun t=>P t (g i)) E C sp (fun t=>lp t _) (fun t=>ap t i) (fun t=>ap t j)
        (fun t=>Tp t i) (fun t=>Tp t j) (fun t=>N0 t i) (fun t=>N0 t j) C0
        (fun t=>L0 t _) (fun t=>(box t i).1) (fun t=>by rw [h];exact (box t j).2)
        (fun t=>nL t i) (fun t=>by rw [h];exact nP t j) coarse (small (g i))
    · exact owner_cross_rate_witness_entry s _ _ _ sp (fun t=>Tp t i) (fun t=>Tp t j)
        (cross i j h) E C C0 (sharp (fun E=>h (congrArg g E)))
  · intro i E C C0 coarse
    apply scaled_owner_to_free_compare_weights s _ (fun t=>T t i) E sp (fun t=>θp t i)
      (fun t=>Tp t i) (fun t=>(bounds t i).1)
    exact scaled_home_to_free_entries_vanish s (fun t=>lam t (g i)) (fun t=>α t i) (fun t=>T t i)
      (fun t=>N t i) (fun _=>1) (fun t=>L t (g i)) (fun t=>w t (g i)) E C 1 sp
      (fun t=>Tp t i) (fun t=>wp t _) (fun t=>lp t _) (fun t=>L0 t _) (fun _=>by grind only)
      C0 (fun _=>AwgnFieldToolkit.le_refl) (fun t=>(box t i).1) (fun t=>nL t i)
      (fun t=>by simpa only [Lean.Grind.Semiring.mul_one] using coarse t)
      (smallL (g i)) (room (g i)) (mass (g i))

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
