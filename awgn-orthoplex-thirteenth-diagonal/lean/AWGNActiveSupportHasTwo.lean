import AWGNFiniteGuardSupportPartition

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)

theorem fin_injective_length_le {m n : Nat} (E : Fin m→Fin n) (hi : Function.Injective E) : m≤n := by
  have h := (AwgnFieldProjection.nodup_ofFn_injective E hi).length_le_of_subset
    (show List.ofFn E⊆List.finRange n from fun a _=>List.mem_finRange a)
  simpa only [List.length_ofFn,List.length_finRange] using h

set_option maxHeartbeats 12000000 in
theorem partition_nonzero_dependence_into_at_least_two {b d : Nat} (D : Fin b→Fin d→R)
    (dn : ∀ i, ∃ j,D i j≠0) (c : Fin b→R) (c0 : ∀ i,0≤c i)
    (cp : ∃ i,0<c i) (cz : coordinates D c=(fun _=>0))
    (orth : ∀ i j,c i=0→0<c j→dot (D i) (D j)=0) :
    ∃ a k : Nat,a+k=b ∧ 2≤a ∧
      ∃ take : Fin a→Fin b, ∃ stay : Fin k→Fin b,
        Function.Injective take ∧ Function.Injective stay ∧
        (∀ i,0<c (take i)) ∧ (∀ i,c (stay i)=0) ∧ (∀ i j,take i≠stay j) ∧
        coordinates (fun i=>D (take i)) (fun i=>c (take i))=(fun _=>0) ∧
        ∀ i j,dot (D (stay i)) (D (take j))=0 := by
  obtain ⟨a,k,eq,ap,take,stay,ti,si,tp,sz,dis,sum⟩ := finite_guard_support_partition D c c0 cp
  have Z := sum.symm.trans cz
  have atLeast : 2≤a := by
    apply Classical.byContradiction
    intro h
    have one : a=1 := by omega
    subst a
    obtain ⟨j,nz⟩ := dn (take 0)
    have H := congrFun Z j
    change finSum (fun i : Fin 1=>c (take i)*D (take i) j)=0 at H
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at H
    have p := tp 0
    grind only
  exact ⟨a,k,eq,atLeast,take,stay,ti,si,tp,sz,dis,Z,fun i j=>orth _ _ (sz i) (tp j)⟩

theorem positive_two_support_opposed_ratio {d : Nat} (A : Fin 2→Fin d→R)
    (c : Fin 2→R) (cp : ∀ i,0<c i) (cz : coordinates A c=(fun _=>0)) :
    ∃ r : R,0<r ∧ ∀ j,A 0 j+r*A 1 j=0 := by
  let r := c 1/c 0
  have p := (dual_positive_quantities_nonzero _ _ (cp 1) (cp 0)).2.2.2
  refine ⟨r,p,?_⟩
  intro j
  have H := congrFun cz j
  change finSum (fun i : Fin 2=>c i*A i j)=0 at H
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
    AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at H
  have E := AwgnFieldToolkit.div_mul_cancel (a:=c 1) (show c 0≠0 by have p:=cp 0;grind only)
  have I := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show c 0≠0 by have p:=cp 0;grind only)
  change r*c 0=c 1 at E
  have Z : (A 0 j+r*A 1 j)*c 0=0 := by grind only
  have G := congrArg (fun a:R=>a*(1/c 0)) Z
  grind only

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
