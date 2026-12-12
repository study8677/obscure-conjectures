import AWGNStableGroupsAfterLastGuardSeven
import AWGNOmitFamilyIndex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 16500000 in
theorem selected_last_activation_stable_family_finish_seven {m n h f g k : Nat} (ar ar0 : Fin (k+1)→Nat)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : (i : Fin (k+1))→Fin (ar i+1)→CentroidBlock m) (ag : ∀ i j,good (A i j)) (ai : ∀ i,Function.Injective (A i))
    (aa : ∀ i j,i≠j→∀ u w,A i u≠A j w)
    (α : Nat→(i : Fin (k+1))→Fin (ar i+1)→R) (αp : ∀ t i j,0≤α t i j) (αm : ∀ t i,finSum (α t i)=1)
    (P : ∀ i,PreparedBlockCrossBudget W Z o good s K S (A i) (fun t=>α t i))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j k,F i≠A j k) (f0 : ∀ i j,RealConverges (fun t=>Z t (F i) j) 0)
    (D : CentroidBlock m) (dg : good D) (da : ∀ i j,D≠A i j) (df : ∀ i,D≠F i)
    (sel : Fin (k+1))
    (stable : ∀ i,i≠sel→∀ j,RealConverges (fun t=>orthogonalResidual (fun k=>W t ((P i).p k)) ((P i).hp t)
      (coordinates (fun k=>Z t (A i k)) (α t i)) j) 0)
    (E : Fin h→Fin (n+7)→R)
    (act : ActivatedSimplexGuards W Z o good s K H Q S G fr (appendReservedOwner (A sel) D) E)
    (C : (i : Fin (k+1))→Fin (ar0 i)→CentroidBlock m) (cg : ∀ i j,good (C i j))
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R)
    (cz : ∀ i j,ω (C i j)=0) (ca : ∀ i,i≠sel→∀ j k,C i j≠A sel k) (cd : ∀ i,i≠sel→∀ j,C i j≠D)
    (γ : (i : Fin (k+1))→Fin (ar0 i)→R) (γp : ∀ i j,0<γ i j)
    (γz : ∀ i,coordinates (fun j=>v (C i j)) (γ i)=(fun _=>0))
    (D' : Fin g→CentroidBlock m) (dg' : ∀ i,good (D' i)) (dz' : ∀ i,ω (D' i)=0)
    (da' : ∀ i j,D' i≠A sel j) (dd : ∀ i,D' i≠D)
    (hist : ∀ i,HistoricalGuardSponsor W Z o good s K S (v (D' i)))
    (sdis : ∀ i j k,(hist i).atoms j≠A sel k) (sdisD : ∀ i j,(hist i).atoms j≠D)
    (span : ∀ x : Fin (n+7)→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
      (∀ i,i≠sel→∀ j,dot (v (C i j)) x=0)→(∀ i,dot (v (D' i)) x=0)→x=(fun _=>0)) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    Nonempty (StableGroupTargetWitness (k+1) good Z F) := by
  intro inv iw iv
  let X := appendReservedOwner (A sel) D
  let ix := omitFamilyIndex sel
  have ixn i : ix i≠sel := omitFamilyIndex_not sel i
  have ixi : Function.Injective ix := omitFamilyIndex_inj sel
  have xg i : good (X i) := Fin.addCases (motive:=fun i=>good (X i))
    (fun i=>by simpa only [X,append_reserved_owner_left] using ag sel i)
    (fun _=>by simpa only [X,append_reserved_owner_right] using dg) i
  have xi : Function.Injective X := append_reserved_owner_injective _ _ (ai sel) (fun i=>Ne.symm (da sel i))
  have dis Y (ya : ∀ j,Y≠A sel j) (yd : Y≠D) i : Y≠X i :=
    Fin.addCases (motive:=fun i=>Y≠X i)
      (fun j=>by simpa only [X,append_reserved_owner_left] using ya j)
      (fun _=>by simpa only [X,append_reserved_owner_right] using yd) i
  have kill (x : Fin (n+7)→R) (xw : ∀ i,dot (W0 i) x=0) (xe : ∀ i,dot (E i) x=0)
      (xc : ∀ i j,dot (v (C (ix i) j)) x=0) (xd : ∀ i,dot (v (D' i)) x=0) : x=(fun _=>0) := by
    apply span x xw xe _ xd
    intro i ne j
    obtain bad|⟨k,rfl⟩ := omitFamilyIndex_covers sel i
    · exact (ne bad).elim
    · exact xc k j
  exact stable_groups_after_last_guard_seven (fun i=>ar (ix i)) (fun i=>ar0 (ix i))
    W W0 WL Z o good s K H Q S G sp fr X xg xi E act
    (fun i=>A (ix i)) (fun i=>ag (ix i))
    (fun i j=>dis _ (aa (ix i) sel (ixn i) j) (Ne.symm (da _ _)))
    (fun i j ne=>aa (ix i) (ix j) (fun e=>ne (ixi e)))
    (fun t i=>α t (ix i)) (fun t i=>αp t (ix i)) (fun t i=>αm t (ix i)) (fun i=>P (ix i))
    (fun i=>stable (ix i) (ixn i)) F fg fi (fun i=>dis _ (fa i sel) (Ne.symm (df i))) (fun i j=>fa i (ix j)) f0
    (fun i=>C (ix i)) (fun i=>cg (ix i)) v ω (fun i=>cz (ix i))
    (fun i j=>dis _ (ca (ix i) (ixn i) j) (cd (ix i) (ixn i) j))
    (fun i=>γ (ix i)) (fun i=>γp (ix i)) (fun i=>γz (ix i))
    D' dg' dz' (fun i=>dis _ (da' i) (dd i)) hist (fun i j=>dis _ (sdis i j) (sdisD i j)) kill iw iv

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
