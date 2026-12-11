import AWGNSaturatedGuardCircuitNormalize
import AWGNCompactNormalDimensionNoGuards
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 14000000 in
theorem saturated_guard_circuit_extract {n b u a : Nat}
    (N : Fin n→Fin (n+b)→R) (Ni : CoordinateIndependent N)
    (V : Fin u→Fin (n+b)→R) (Nv : ∀ i j,dot (N i) (V j)=0)
    (tag : Fin b→Fin u) (ti : Function.Injective tag)
    (Gi : CoordinateIndependent (fun j=>V (tag j)))
    (g : Fin u→R) (I : Fin (a+1)→Fin u) (c : Fin (a+1)→R)
    (lo : 1≤a) (Ii : Function.Injective I) (Iz : ∀ i,g (I i)=0)
    (cp : ∀ i,0<c i) (cz : coordinates (fun i=>V (I i)) c=(fun _=>0))
    (bas : ∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i))))
    (out : ∀ t,(∀ j,I j≠t)→∀ j,dot (V (I j)) (V t)=0) :
    ∃ (i : Fin u) (D : Fin a→Fin b) (r : Fin a→R),
      (∀ d,i≠tag d) ∧ g i=0 ∧ Function.Injective D ∧ (∀ j,0<r j) ∧
      V i=(fun j=> -(coordinates (fun d=>V (tag (D d))) r j)) ∧
      (∀ t,t≠i→(∀ x,t≠tag (D x))→dot (V i) (V t)=0 ∧ (∀ d,dot (V (tag (D d))) (V t)=0)) := by
  classical
  have existence : ∃ i,∀ d,I i≠tag d := by
    apply Classical.byContradiction
    intro ne
    have all i : ∃ d,I i=tag d := by
      apply Classical.byContradiction
      intro h
      exact ne ⟨i,fun d eq=>h ⟨d,eq⟩⟩
    let D i := Classical.choose (all i)
    have eq i : I i=tag (D i) := Classical.choose_spec (all i)
    have di : Function.Injective D := fun i j e=>Ii ((eq i).trans ((congrArg tag e).trans (eq j).symm))
    have indep := independent_injective_owner_subframe _ Gi D di
    have h := indep c (fun j=>by simpa only [coordinates,eq] using congrFun cz j) 0
    have hz := cp 0
    grind only
  obtain ⟨i,is⟩ := existence
  cases a with
  | zero => omega
  | succ a =>
    have others j (ji : j≠i) : ∃ d,I j=tag d := by
      apply Classical.byContradiction
      intro ns
      exact ji (saturated_guard_circuit_at_most_one_foreign N Ni V Nv tag ti Gi I (bas 0)
        out j i (fun d eq=>ns ⟨d,eq⟩) is)
    obtain ⟨D,r,di,rp,de,opp⟩ := normalize_single_foreign_guard_circuit V tag I Ii c cp cz bas i others
    refine ⟨I i,D,r,is,Iz i,di,rp,opp,?_⟩
    intro t ti' tg
    have ut j : I j≠t := by
      intro e
      by_cases j0 : j=i
      · exact ti' (e.symm.trans (congrArg I j0))
      · obtain ⟨l,le⟩ := finExcept_covers i j j0
        exact tg l (e.symm.trans ((congrArg I le).symm.trans (de l)))
    exact ⟨out t ut i,fun d=>by simpa only [de] using out t ut (finExcept i d)⟩

set_option maxHeartbeats 15000000 in
theorem saturated_guard_compact_step {n u b : Nat}
    (N : Fin n→Fin (n+b)→R) (Ni : CoordinateIndependent N)
    (Raw Pr : Nat→Fin u→Fin (n+b)→R) (K : R)
    (w : Nat→Fin u→R) (g : Fin u→R) (V : Fin u→Fin (n+b)→R)
    (wn : ∀ i j,dot (N j) (V i)=0)
    (wp : ∀ t i,0<w t i) (nz : ∀ i,g i=0→∃ j,V i j≠0)
    (wl : ∀ i,RealConverges (fun t=>w t i) (g i))
    (vl : ∀ i j,RealConverges (fun t=>w t i*Pr t i j) (V i j))
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Pr t i) (Pr t j)) K)
    (tag : Fin b→Fin u) (ti : Function.Injective tag)
    (Gi : CoordinateIndependent (fun j=>V (tag j))) :
    HasTargetDotEdges (u-b) Raw ∨
    ∃ (a : Nat) (i : Fin u) (D : Fin a→Fin b) (r : Fin a→R),
      1≤a ∧ a≤b ∧ (∀ d,i≠tag d) ∧ g i=0 ∧ Function.Injective D ∧ (∀ j,0<r j) ∧
      V i=(fun j=> -(coordinates (fun d=>V (tag (D d))) r j)) ∧
      (∀ t,t≠i→(∀ x,t≠tag (D x))→dot (V i) (V t)=0 ∧ (∀ d,dot (V (tag (D d))) (V t)=0)) := by
  rcases compact_normal_dimension_no_guards N Ni Raw Pr K w g V wn wp nz wl vl rel with w|⟨a,I,c,lo,hi,Ii,Iz,cp,cz,bas,out,_⟩
  · exact Or.inl w
  · obtain ⟨i,D,r,is,iz,di,rp,opp,ext⟩ := saturated_guard_circuit_extract N Ni V (fun a b=>wn b a) tag ti Gi
      g I c lo Ii Iz cp cz bas out
    exact Or.inr ⟨a,i,D,r,lo,hi,is,iz,di,rp,opp,ext⟩

set_option maxHeartbeats 15000000 in
theorem saturated_guard_compact_step_of_eq {n u b d : Nat}
    (dim : n+b=d)
    (N : Fin n→Fin d→R) (Ni : CoordinateIndependent N)
    (Raw Pr : Nat→Fin u→Fin d→R) (K : R)
    (w : Nat→Fin u→R) (g : Fin u→R) (V : Fin u→Fin d→R)
    (wn : ∀ i j,dot (N j) (V i)=0)
    (wp : ∀ t i,0<w t i) (nz : ∀ i,g i=0→∃ j,V i j≠0)
    (wl : ∀ i,RealConverges (fun t=>w t i) (g i))
    (vl : ∀ i j,RealConverges (fun t=>w t i*Pr t i j) (V i j))
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Pr t i) (Pr t j)) K)
    (tag : Fin b→Fin u) (ti : Function.Injective tag)
    (Gi : CoordinateIndependent (fun j=>V (tag j))) :
    HasTargetDotEdges (u-b) Raw ∨
    ∃ (a : Nat) (i : Fin u) (D : Fin a→Fin b) (r : Fin a→R),
      1≤a ∧ a≤b ∧ (∀ d,i≠tag d) ∧ g i=0 ∧ Function.Injective D ∧ (∀ j,0<r j) ∧
      V i=(fun j=> -(coordinates (fun d=>V (tag (D d))) r j)) ∧
      (∀ t,t≠i→(∀ x,t≠tag (D x))→dot (V i) (V t)=0 ∧ (∀ d,dot (V (tag (D d))) (V t)=0)) := by
  subst d
  exact saturated_guard_compact_step N Ni Raw Pr K w g V wn wp nz wl vl rel tag ti Gi

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
