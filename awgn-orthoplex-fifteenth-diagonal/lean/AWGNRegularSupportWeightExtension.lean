import AWGNThreeRegularSupportCensus
import AWGNInactiveRegularVirtualProfile

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_zero CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos div_mul_cancel)

noncomputable def extendRegularWeight {r m : Nat} (A : Fin r→Fin m) (β : Fin r→R) (j : Fin m) : R :=
  finSum (fun l=>mask (A l) j (β l))

theorem extend_regular_weight_at_active {r m : Nat} (A : Fin r→Fin m) (inj : Function.Injective A)
    (β : Fin r→R) (i : Fin r) : extendRegularWeight A β (A i)=β i := by
  classical
  have eq : (fun l=>mask (A l) (A i) (β l))=(fun l=>if l=i then β i else 0) := by
    funext l
    by_cases h : l=i
    · subst l;simp only [mask,ite_true]
    · have ne : A l≠A i := fun q=>h (inj q)
      simp only [mask,h,ne,ite_false]
  rw [extendRegularWeight,eq,AwgnFieldProjection.finSum_single]

theorem extend_regular_weight_at_inactive {r m : Nat} (A : Fin r→Fin m)
    (β : Fin r→R) (i : Fin m) (ne : ∀ j,A j≠i) : extendRegularWeight A β i=0 := by
  have E : (fun l=>mask (A l) i (β l))=(fun _=>0) := by
    funext j
    simp only [mask,ne,ite_false]
  rw [extendRegularWeight,E,finSum_zero]

theorem extend_regular_weight_coordinates {r m d : Nat} (A : Fin r→Fin m)
    (β : Fin r→R) (V : Fin m→Fin d→R) :
    coordinates V (extendRegularWeight A β)=coordinates (fun i=>V (A i)) β := by
  classical
  have J (i : Fin m) (j : Fin d) :
      extendRegularWeight A β i*V i j=finSum (fun l=>mask (A l) i (β l*V (A l) j)) := by
    unfold extendRegularWeight
    rw [AwgnFieldToolkit.mul_comm,←AwgnFieldProjection.finSum_scale]
    congr 1
    funext l
    by_cases E : A l=i
    · simp only [mask,E,ite_true,AwgnFieldToolkit.mul_comm]
    · simp only [mask,E,ite_false,AwgnFieldToolkit.mul_zero]
  funext j
  unfold coordinates
  simp only [J]
  exact bucket_total A (fun l=>β l*V (A l) j)

set_option maxHeartbeats 2700000 in
theorem regular_support_virtual_mask_weights {r m : Nat}
    (A : Fin r→Fin m) (inj : Function.Injective A)
    (β : Nat→Fin r→R) (w : Nat→R) (z : Nat→Fin m→R) (c : Fin r→R)
    (βp : ∀ t i,0<β t i) (wp : ∀ t,0<w t) (zp : ∀ t i,0<z t i) (cp : ∀ i,0<c i)
    (βL : ∀ i,RealConverges (fun t=>w t*β t i/z t (A i)) (c i)) :
    ∃ η θ : Nat→Fin m→R,∃ C : Fin m→R,
      (∀ t i,η t i=extendRegularWeight A (β t) i) ∧
      (∀ t i,0≤η t i ∧ η t i≤θ t i ∧ 0<θ t i) ∧
      (∀ t i,η t (A i)=β t i ∧ θ t (A i)=β t i) ∧
      (∀ t i,(∀ j,A j≠i)→η t i=0 ∧ θ t i=z t i/w t) ∧
      (∀ i,0<C i) ∧ (∀ i,RealConverges (fun t=>w t*θ t i/z t i) (C i)) := by
  classical
  let η := fun t=>extendRegularWeight A (β t)
  let θ := fun t i=>if ∃ j,A j=i then η t i else z t i/w t
  let C := fun i=>if e : ∃ j,A j=i then c (Classical.choose e) else 1
  have ac t i : η t (A i)=β t i ∧ θ t (A i)=β t i := by
    have E := extend_regular_weight_at_active A inj (β t) i
    exact ⟨E,by simpa only [θ,ite_eq_left (show ∃ j,A j=A i from ⟨i,rfl⟩)] using E⟩
  have bc t i (ne : ∀ j,A j≠i) : η t i=0 ∧ θ t i=z t i/w t :=
    ⟨extend_regular_weight_at_inactive A (β t) i ne,by
      simp only [θ,ite_eq_right (show ¬∃ j,A j=i from fun ⟨j,e⟩=>ne j e)]⟩
  refine ⟨η,θ,C,fun _ _=>rfl,?_,ac,bc,?_,?_⟩
  · intro t i
    by_cases E : ∃ j,A j=i
    · obtain ⟨j,rfl⟩ := E
      rw [(ac t j).1,(ac t j).2]
      exact ⟨le_of_lt (βp t j),AwgnFieldToolkit.le_refl,βp t j⟩
    · have Eq := bc t i (fun j h=>E ⟨j,h⟩)
      rw [Eq.1,Eq.2]
      have P := (dual_positive_quantities_nonzero _ _ (zp t i) (wp t)).2.2.2
      exact ⟨AwgnFieldToolkit.le_refl,le_of_lt P,P⟩
  · intro i
    dsimp [C]
    split
    · exact cp _
    · grind only
  · intro i
    by_cases h : ∃ j,A j=i
    · let j := Classical.choose h
      have E : A j=i := Classical.choose_spec h
      have Eq t : θ t i=β t j := by rw [←E];exact (ac t j).2
      have zE t : z t i=z t (A j) := by rw [E]
      simpa only [C,dite_eq_left h,Eq,zE] using βL j
    · have Eq t := (bc t i (fun j e=>h ⟨j,e⟩)).2
      have cE : C i=1 := by simp only [C,dite_eq_right h]
      have E t : w t*θ t i/z t i=1 := by
        rw [Eq]
        have A := div_mul_cancel (a:=z t i) (show w t≠0 by have P:=wp t;grind only)
        have B := div_mul_cancel (a:=1) (show z t i≠0 by have P:=zp t i;grind only)
        grind only
      simpa only [E,cE] using limit_const (1:R)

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
