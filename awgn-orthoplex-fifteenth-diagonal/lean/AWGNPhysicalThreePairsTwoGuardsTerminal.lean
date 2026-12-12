import AWGNThreePairsTwoGuardLayout
import AWGNPhysicalFlatCenteredInput
import AWGNPhysicalFlatCenteredFamilyTerminalSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors CoordinateIndependent)

set_option maxHeartbeats 17000000 in
theorem physical_three_pairs_two_guards_terminal {m n f : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R}
    (fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (C : ∀ k : Fin 5,Fin (threePairsTwoGuardRank k+1)→CentroidBlock m)
    (cg : ∀ k j,C k j∈base) (ci : ∀ k,Function.Injective (C k))
    (cd : ∀ k l,k≠l→∀ i j,C k i≠C l j)
    (P : ∀ k,PhysicalFlatCenteredInput W W0 Z o (fun D=>D∈base) s K H Q S G fr v
      (threePairsTwoGuardRank k) (C k))
    (F : Fin f→CentroidBlock m) (y : Fin f→Fin (n+7)→R)
    (fg : ∀ i,F i∈base) (fa : ∀ i k j,F i≠C k j)
    (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (sp : ∀ t,0<s t)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (pick : Fin 3→Sigma (fun k=>Fin (threePairsTwoGuardRank k+1)))
    (q : Fin 4→R) (qp : ∀ i,0<q i) :
    let E := fun i : Fin 4=>(P i.succ).prepare.head
    let T := fun i=>v (C (pick i).1 (pick i).2)
    CoordinateIndependent (joinVectors E T) →
    (∀ i j,dot (W0 i) (joinVectors E T j)=0) →
    (∀ i j,dot (joinVectors E T i) (y j)=0) →
    coordinates E q=(fun j=> -((P 0).prepare.head j)) →
    OneMacroTerminalSevenResidual base Z F (f+1) := by
  intro E T ei ew ey bal
  let owner := threePairsTwoGuardOwner
  let slot := threePairsTwoGuardSlot
  let idx := threePairsTwoGuardIndex
  let A i := C (owner i) (slot i)
  have ai : Function.Injective A := by
    intro i j e
    have ow : owner i=owner j :=
      Classical.byContradiction (fun h=>cd _ _ h _ _ e)
    have matchIdx (k l : Fin 5) (e : k=l)
        (i : Fin (threePairsTwoGuardRank k+1)) (j : Fin (threePairsTwoGuardRank l+1))
        (e' : C k i=C l j) : idx k i=idx l j := by
      subst l
      rw [ci _ e']
    have eq := matchIdx _ _ ow (slot i) (slot j) e
    simpa only [idx,owner,slot,threePairsTwoGuard_index_owner_slot] using eq
  have atIdx k j : A (idx k j)=C k j := by
    have matchSite (k l : Fin 5) (e : k=l)
        (i : Fin (threePairsTwoGuardRank k+1)) (j : Fin (threePairsTwoGuardRank l+1))
        (e' : idx k i=idx l j) : C k i=C l j := by
      subst l
      rw [threePairsTwoGuard_index_injective _ e']
    have e : owner (idx k j)=k := threePairsTwoGuard_owner_index k j
    have b : idx (owner (idx k j)) (slot (idx k j))=idx k j :=
      threePairsTwoGuard_index_owner_slot (idx k j)
    exact matchSite _ _ e _ _ b
  exact physical_flat_centered_family_terminal_seven fr ω v A 0
    (fun i=>cg (owner i) (slot i)) ai F y fg (fun i j=>fa i (owner j) (slot j)) yl WL sp iw iv
    threePairsTwoGuardRank idx owner slot threePairsTwoGuard_index_owner_slot threePairsTwoGuard_owner_index
    threePairsTwoGuard_index_injective C atIdx (fun k=>(P k).prepare) pick (by decide) q qp
    (fun k l ne=>(P k).relative_cross (P l) (cd k l ne)) ei ew ey bal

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
