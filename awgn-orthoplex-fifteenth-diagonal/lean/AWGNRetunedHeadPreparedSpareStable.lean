import AWGNRetunedPreparedHeadExternalSponsorZero
import AWGNPreparedFamilyZeroTargetEdges
import AWGNStableGroupsAfterLastGuard

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 15000000 in
theorem retuned_head_and_prepared_spare_stable_six {m n a c e b f : Nat}
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (α : Nat→Fin (a+1)→R) (αp : ∀ t i,0<α t i) (αm : ∀ t,finSum (α t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*α t j/α t i) 0)
    (E : Fin e→Fin (n+6)→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+6)→R)
    (probe : ∀ t i,dot (E i) (orthogonalResidual (W t) (fr.2.2.2.2.2.2.2.1 t)
      (coordinates (fun j=>Z t (A j)) (α t)))=0)
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (D : CentroidBlock m) (dg : good D) (dz : ω D=0) (da : ∀ i,D≠A i)
    (sponsor : HistoricalGuardSponsor W Z o good s K S (v D)) (dis : ∀ i j,sponsor.atoms i≠A j)
    (B : Fin b→CentroidBlock m) (bg : ∀ i,good (B i)) (bz : ∀ i,ω (B i)=0) (ba : ∀ i j,B i≠A j)
    (l : Fin b→R) (lp : ∀ i,0<l i) (lz : coordinates (fun j=>v (B j)) l=(fun _=>0))
    (span : ∀ x : Fin (n+6)→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
      dot (v D) x=0→(∀ j,dot (v (B j)) x=0)→x=(fun _=>0))
    (C : Fin (c+1)→CentroidBlock m) (cg : ∀ i,good (C i)) (ca : ∀ i j,C i≠A j)
    (β : Nat→Fin (c+1)→R) (βp : ∀ t i,0≤β t i) (βm : ∀ t,finSum (β t)=1)
    (PC : PreparedBlockCrossBudget W Z o good s K S C β)
    (c0 : ∀ j,RealConverges (fun t=>orthogonalResidual (fun i=>W t (PC.p i)) (PC.hp t)
      (coordinates (fun j=>Z t (C j)) (β t)) j) 0)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fc : ∀ i j,F i≠C j)
    (f0 : ∀ i j,RealConverges (fun t=>Z t (F i) j) 0) :
    Nonempty (StableGroupTargetWitness 2 good Z F) := by
  obtain ⟨σ,ss,PA,z⟩ := retuned_prepared_head_zero_from_exterior_sponsor W W0 WL Z o good s K H Q S G sp fr
    A ag ai α αp αm rate E ω v probe iw iv D dg dz da sponsor dis B bg bz ba l lp lz span
  let ar : Fin 2→Nat := Fin.cases a (fun _ : Fin 1=>c)
  let atoms : (i : Fin 2)→Fin (ar i+1)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (ar i+1)→CentroidBlock m) A (fun _=>C)
  let γ : Nat→(i : Fin 2)→Fin (ar i+1)→R := fun t=>
    Fin.cases (motive:=fun i=>Fin (ar i+1)→R) (α (σ t)) (fun _=>β (σ t))
  let prep : ∀ i,PreparedBlockCrossBudget (fun t=>W (σ t)) (fun t=>Z (σ t)) o good (fun t=>s (σ t)) K S
      (atoms i) (fun t=>γ t i) :=
    Fin.cases (motive:=fun i=>PreparedBlockCrossBudget _ _ o good _ K S (atoms i) (fun t=>γ t i))
      PA (fun _=>PC.alongPreparedFamily σ ss)
  have gg i : ∀ j,good (atoms i j) := Fin.cases (motive:=fun i=>∀ j,good (atoms i j)) ag (fun _=>cg) i
  have ab i j (ne : i≠j) : ∀ u v,atoms i u≠atoms j v := by
    revert ne
    refine Fin.cases (motive:=fun i=>i≠j→∀ u v,atoms i u≠atoms j v) ?_ ?_ i
    · exact Fin.cases (motive:=fun j=>0≠j→∀ u v,atoms 0 u≠atoms j v)
        (fun ne=>(ne rfl).elim) (fun _ _ u v=>Ne.symm (ca v u)) j
    · intro i
      exact Fin.cases (motive:=fun j=>i.succ≠j→∀ u v,atoms i.succ u≠atoms j v)
        (fun _ u v=>ca u v) (fun j ne=>(ne (congrArg Fin.succ (Subsingleton.elim i j))).elim) j
  have fd a i : ∀ j,F a≠atoms i j := Fin.cases (motive:=fun i=>∀ j,F a≠atoms i j)
    (fa a) (fun _=>fc a) i
  have gp t i : ∀ j,0≤γ t i j := Fin.cases (motive:=fun i=>∀ j,0≤γ t i j)
    (fun j=>le_of_lt (αp (σ t) j)) (fun _=>βp (σ t)) i
  have gm t i : finSum (γ t i)=1 := Fin.cases (motive:=fun i=>finSum (γ t i)=1)
    (αm (σ t)) (fun _=>βm (σ t)) i
  have zr i j : RealConverges (fun t=>orthogonalResidual (fun k=>W (σ t) ((prep i).p k)) ((prep i).hp t)
    (coordinates (fun k=>Z (σ t) (atoms i k)) (γ t i)) j) 0 :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>orthogonalResidual (fun k=>W (σ t) ((prep i).p k)) ((prep i).hp t)
      (coordinates (fun k=>Z (σ t) (atoms i k)) (γ t i)) j) 0)
      (z j) (fun _=>limit_along_strict_steps _ _ (c0 j) σ ss) i
  have ed := prepared_block_family_zero_target_edges (fun i=>ar i+1)
    (fun t=>W (σ t)) (fun t=>Z (σ t)) o good (fun t=>s (σ t)) K S (fun t=>sp (σ t))
    atoms gg ab γ gp gm prep F fg fd
    (fun t i j ne=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (σ t) _ _ (fg i) (fg j) (fun e=>ne (fi e)))
    (fun i j=>limit_along_strict_steps _ _ (f0 i j) σ ss) zr
  exact ⟨⟨σ,ss,ar,atoms,gg,ab,(fun i j a=>Ne.symm (fd a i j)),γ,gp,gm,ed⟩⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
