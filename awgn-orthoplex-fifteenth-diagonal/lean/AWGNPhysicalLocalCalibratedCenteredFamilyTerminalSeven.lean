import AWGNPhysicalCalibratedCenteredFamilyTerminalSeven
import AWGNPhysicalCenteredRateGroup
import AWGNPhysicalCenteredGroupsFullTerminalSeven
import AWGNPhysicalFlatCenteredGroup
import AWGNCenteredGroupCoordinateFiber
import AWGNNestedMacroCrossDeficitDominates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos)

set_option maxHeartbeats 20000000 in
theorem physical_local_calibrated_centered_family_terminal_seven {m n f a b c : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R}
    (fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (A : Fin a→CentroidBlock m) (ix : Fin a) (ag : ∀ i,A i∈base) (ai : Function.Injective A)
    (F : Fin f→CentroidBlock m) (y : Fin f→Fin (n+7)→R)
    (fg : ∀ i,F i∈base) (fa : ∀ i j,F i≠A j)
    (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (sp : ∀ t,0<s t)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (ar : Fin (b+1)→Nat) (idx : ∀ k,Fin (ar k+1)→Fin a)
    (group : Fin a→Fin (b+1)) (slot : ∀ i,Fin (ar (group i)+1))
    (idx_back : ∀ i,idx (group i) (slot i)=i)
    (group_back : ∀ k j,group (idx k j)=k)
    (idx_inj : ∀ k,Function.Injective (idx k))
    (C : ∀ k,Fin (ar k+1)→CentroidBlock m) (at_ix : ∀ k j,A (idx k j)=C k j)
    (P : ∀ k,PhysicalCenteredRateGroup W Z o (fun D=>D∈base) (C k) s K H Q S G fr)
    (T : Fin c→Fin (n+7)→R) (size : b+c=7) (target : Fin c→Fin (b+1))
    (Cal : Nat→(j : Fin c)→Fin (ar (target j)+1)→R)
    (q : Fin b→R) (qp : ∀ i,0<q i) :
    let U := fun t k=>coordinates (fun j=>Z t (C k j)) ((P k).α t)
    let E := fun i : Fin b=>(P i.succ).head
    (∀ j k,RealConverges (fun t=>coordinates
      (fun a=>orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t) (Z t (C (target j) a))) (Cal t j) k) (T j k)) →
    (∀ j i,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs
      (Cal t j i/((P (target j)).w t*(P (target j)).α t i))≤M) →
    (∀ k l,k≠l→RelativeScoreTail (fun t=>dot (U t k) (U t l))
      (fun t=>dot ((P k).own t) ((P l).own t)) K) →
    CoordinateIndependent (joinVectors E T) →
    (∀ i j,dot (W0 i) (joinVectors E T j)=0) →
    (∀ i j,dot (joinVectors E T i) (y j)=0) →
    coordinates E q=(fun j=> -((P 0).head j)) →
    OneMacroTerminalSevenResidual base Z F (f+1) := by
  intro U E cp cb rel ei ew ey balance
  classical
  let ref t i := (P (group i)).w t*(P (group i)).α t (slot i)
  let V t i := orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t) (Z t (A i))
  let Ca t j i := if h : group i=target j then Cal t j (Fin.cast (congrArg (fun k=>ar k+1) h) (slot i)) else 0
  have fiber i k : group i=k ↔ ∃ j,idx k j=i := by
    constructor
    · intro h
      subst k
      exact ⟨slot i,idx_back i⟩
    · rintro ⟨j,h⟩
      rw [←h,group_back]
  have hit t j i : Ca t j (idx (target j) i)=Cal t j i := by
    have eq := group_back (target j) i
    unfold Ca
    rw [dite_eq_left eq]
    have h := idx_back (idx (target j) i)
    have al (k : Fin (b+1)) (eq : k=target j) (u : Fin (ar k+1))
        (hi : idx k u=idx (target j) i) : Fin.cast (congrArg (fun k=>ar k+1) eq) u=i := by
      subst k
      exact idx_inj _ hi
    rw [al _ eq _ h]
  have mac j k : RealConverges (fun t=>coordinates (V t) (Ca t j) k) (T j k) := by
    have eq t : coordinates (V t) (Ca t j) k=
      coordinates (fun a=>orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t) (Z t (C (target j) a))) (Cal t j) k := by
      have eq : (fun i=>if group i=target j then Ca t j i else 0)=Ca t j := by
        funext i
        by_cases h : group i=target j
        · simp only [h,ite_true]
        · rw [ite_eq_right h,show Ca t j i=0 from dite_eq_right h]
      rw [← eq]
      rw [centered_coordinate_fiber (V t) (Ca t j) group (target j) (idx (target j))
        (idx_inj _) (fun i=>fiber i _) k]
      simp only [hit,V,at_ix]
    simpa only [eq] using cp j k
  have room j i : ∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (Ca t j i/ref t i)≤M := by
    by_cases eq : group i=target j
    · let u := Fin.cast (congrArg (fun k=>ar k+1) eq) (slot i)
      have eqR t : ref t i=(P (target j)).w t*(P (target j)).α t u := by
        have h (k : Fin (b+1)) (he : k=target j) (x : Fin (ar k+1)) :
            (P k).w t*(P k).α t x=(P (target j)).w t*(P (target j)).α t (Fin.cast (congrArg (fun k=>ar k+1) he) x) := by
          subst k
          rfl
        exact h _ eq _
      have C t : Ca t j i=Cal t j u := dite_eq_left eq
      simpa only [eqR,C] using cb j u
    · refine ⟨0,AwgnFieldToolkit.le_refl,0,fun t _=>?_⟩
      have p : 0<ref t i := AwgnFieldToolkit.mul_pos ((P (group i)).wp t) ((P (group i)).ap t _)
      have n : ref t i≠0 := by grind only
      have h := AwgnFieldToolkit.div_mul_cancel (a:=(0:R)) n
      have z : (0:R)/ref t i=0 := by grind only
      simp only [Ca,dite_eq_right eq,z]
      unfold realAbs
      split <;> grind only
  exact physical_calibrated_centered_family_terminal_seven fr ω v A ix ag ai F y fg fa yl WL sp iw iv ar idx group slot
    idx_back group_back idx_inj C at_ix P T size Ca q qp mac room rel ei ew ey balance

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
