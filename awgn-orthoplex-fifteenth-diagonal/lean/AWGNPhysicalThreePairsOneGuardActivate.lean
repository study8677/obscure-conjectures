import AWGNThreePairsOneGuardLayout
import AWGNPhysicalFlatCenteredInput
import AWGNPhysicalFlatCenteredFamilyActivationSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors CoordinateIndependent)

set_option maxHeartbeats 17000000 in
theorem physical_three_pairs_one_guard_activate {m n : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R}
    (fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G)
    (v : CentroidBlock m→Fin (n+7)→R)
    (C : ∀ k : Fin 4,Fin (threePairsOneGuardRank k+1)→CentroidBlock m)
    (cg : ∀ k j,C k j∈base) (ci : ∀ k,Function.Injective (C k))
    (cd : ∀ k l,k≠l→∀ i j,C k i≠C l j)
    (P : ∀ k,PhysicalFlatCenteredInput W W0 Z o (fun D=>D∈base) s K H Q S G fr v
      (threePairsOneGuardRank k) (C k))
    (sp : ∀ t,0<s t)
    (pick : Fin 3→Sigma (fun k=>Fin (threePairsOneGuardRank k+1)))
    (q : Fin 3→R) (qp : ∀ i,0<q i) :
    let E := fun i : Fin 3=>(P i.succ).prepare.head
    let T := fun i=>v (C (pick i).1 (pick i).2)
    CoordinateIndependent (joinVectors E T) →
    coordinates E q=(fun j=> -((P 0).prepare.head j)) →
    Nonempty (ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr
      (fun i=>C (threePairsOneGuardOwner i) (threePairsOneGuardSlot i)) (joinVectors E T)) := by
  intro E T ei bal
  let owner := threePairsOneGuardOwner
  let slot := threePairsOneGuardSlot
  let idx := threePairsOneGuardIndex
  let A i := C (owner i) (slot i)
  have ai : Function.Injective A := by
    intro i j e
    have ow : owner i=owner j :=
      Classical.byContradiction (fun h=>cd _ _ h _ _ e)
    have matchIdx (k l : Fin 4) (e : k=l)
        (i : Fin (threePairsOneGuardRank k+1)) (j : Fin (threePairsOneGuardRank l+1))
        (e' : C k i=C l j) : idx k i=idx l j := by
      subst l
      rw [ci _ e']
    have eq := matchIdx _ _ ow (slot i) (slot j) e
    simpa only [idx,owner,slot,threePairsOneGuard_index_owner_slot] using eq
  have atIdx k j : A (idx k j)=C k j := by
    have matchSite (k l : Fin 4) (e : k=l)
        (i : Fin (threePairsOneGuardRank k+1)) (j : Fin (threePairsOneGuardRank l+1))
        (e' : idx k i=idx l j) : C k i=C l j := by
      subst l
      rw [threePairsOneGuard_index_injective _ e']
    have e : owner (idx k j)=k := threePairsOneGuard_owner_index k j
    have b : idx (owner (idx k j)) (slot (idx k j))=idx k j :=
      threePairsOneGuard_index_owner_slot (idx k j)
    exact matchSite _ _ e _ _ b
  exact physical_flat_centered_family_activate_seven fr v A 0
    (fun i=>cg (owner i) (slot i)) ai sp
    threePairsOneGuardRank idx owner slot threePairsOneGuard_index_owner_slot threePairsOneGuard_owner_index
    threePairsOneGuard_index_injective C atIdx (fun k=>(P k).prepare) pick q qp
    (fun k l ne=>(P k).relative_cross (P l) (cd k l ne)) ei bal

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
