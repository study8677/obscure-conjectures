import AWGNStableGroupsAfterLastGuardSeven
import AWGNPreparedFamilyLastGuardRoutes
import AWGNPreparedFamilyZeroTargetEdges

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 22000000 in
theorem one_prepared_head_last_guard_dichotomy_seven {m n a f e k : Nat} (b : Fin k→Nat)
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (C : Fin (a+1)→CentroidBlock m) (cg : ∀ i,good (C i)) (ci : Function.Injective C)
    (ref : Fin e→Fin (n+7)→R)
    (act : ActivatedSimplexGuards W Z o good s K H Q S G fr C ref)
    (B : (i : Fin k)→Fin (b i+1)→CentroidBlock m) (bg : ∀ i j,good (B i j))
    (bc : ∀ i j l,B i j≠C l) (bb : ∀ i j,i≠j→∀ u w,B i u≠B j w)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R) (bz : ∀ i j,ω (B i j)=0)
    (pb : ∀ i,SimplexCompactCovering W W0 Z o good (B i) s K S v id)
    (l : (i : Fin k)→Fin (b i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (B i j)) (l i)=(fun _=>0))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fc : ∀ i j,F i≠C j) (fb : ∀ i j k,F i≠B j k)
    (y : Fin f→Fin (n+7)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (Hd : Fin (n+6)→Fin (n+7)→R) (HdI : CoordinateIndependent Hd)
    (D : CentroidBlock m) (dg : good D) (dz : ω D=0)
    (dc : ∀ i,D≠C i)
    (dp : 0<dot (v D) (v D))
    (HDo : ∀ i,dot (Hd i) (v D)=0)
    (xbH : ∀ i j,dot (Hd i) (pb j).val=0) (yH : ∀ i j,dot (Hd i) (y j)=0)
    (xbD : ∀ j,dot (v D) (pb j).val≤0) (yD : ∀ j,dot (v D) (y j)≤0)
    (normal : ∀ x : Fin (n+7)→R,(∀ i,dot (W0 i) x=0)→(∀ j,dot (ref j) x=0)→
      (∀ i j,dot (v (B i j)) x=0)→∀ i,dot (Hd i) x=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    (∀ (σ : Nat→Nat) (_ss : StrictSteps σ) (head : HistoricalCompactOn act W0 ω v σ),
      let τ := fun t=>act.σ (σ t)
      let ar : Fin (k+1)→Nat := Fin.cases a b
      let atoms : (i : Fin (k+1))→Fin (ar i+1)→CentroidBlock m :=
        Fin.cases (motive:=fun i=>Fin (ar i+1)→CentroidBlock m) C B
      let α : Nat→(i : Fin (k+1))→Fin (ar i+1)→R := fun t=>Fin.cases (motive:=fun i=>Fin (ar i+1)→R)
        (act.θ (σ t)) (fun i=>(pb i).α (τ t))
      ∀ prep : ∀ i,PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S (atoms i) (fun t=>α t i),
      let M := fun t i=>coordinates (fun j=>Z (τ t) (atoms i j)) (α t i)
      let res := fun t i=>orthogonalResidual (fun j=>W (τ t) ((prep i).p j)) ((prep i).hp t) (M t i)
      let x : Fin (k+1)→Fin (n+7)→R := Fin.cases head.val (fun j=>(pb j).val)
      let Ω : Fin (k+1)→R := Fin.cases head.weight (fun j=>(pb j).weight)
      ∀ (sel : Fin (k+1)) (β : R),0<β→Ω sel=0→x sel=(fun j=> -(β*v D j)) →
      (∀ i,i≠sel→∀ j,RealConverges (fun t=>res t i j) 0) →
      (∀ i j,RealConverges (fun t=>Z (τ t) (F i) j) 0) →
      Nonempty (StableGroupTargetWitness (k+1) good Z F)) →
    Nonempty (StableGroupTargetWitness (k+1) good Z F) := by
  intro inv iw iv finish
  obtain ⟨σ,ss,⟨head⟩⟩ := act.compactOn_some WL cg ci sp ω v iw iv
  let τ := fun t=>act.σ (σ t)
  have ts := strict_steps_compose_sequences act.σ σ act.ss ss
  let Lτ := fun (u : Nat→R) (c : R) (l : RealConverges u c)=>limit_along_strict_steps u c l τ ts
  let ar : Fin (k+1)→Nat := Fin.cases a b
  let atoms : (i : Fin (k+1))→Fin (ar i+1)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (ar i+1)→CentroidBlock m) C B
  let α : Nat→(i : Fin (k+1))→Fin (ar i+1)→R := fun t=>Fin.cases (motive:=fun i=>Fin (ar i+1)→R)
    (act.θ (σ t)) (fun i=>(pb i).α (τ t))
  let prep : ∀ i,PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S
      (atoms i) (fun t=>α t i) :=
    Fin.cases (motive:=fun i=>PreparedBlockCrossBudget _ _ o good _ K S (atoms i) (fun t=>α t i)) head.block
      (fun j=>((pb j).rebase τ ts).asCrossBudget (fun t=>sp (τ t)))
  let Ω : Fin (k+1)→R := Fin.cases head.weight (fun j=>(pb j).weight)
  let X : Fin (k+1)→Fin (n+7)→R := Fin.cases head.val (fun j=>(pb j).val)
  have goodA i : ∀ j,good (atoms i j) := Fin.cases (motive:=fun i=>∀ j,good (atoms i j)) cg bg i
  have sep i j (ne : i≠j) : ∀ u w,atoms i u≠atoms j w := by
    revert ne
    refine Fin.cases (motive:=fun i=>i≠j→∀ u w,atoms i u≠atoms j w) ?_ ?_ i
    · exact Fin.cases (motive:=fun j=>0≠j→∀ u w,atoms 0 u≠atoms j w)
        (fun h=>(h rfl).elim) (fun j _ u w=>Ne.symm (bc j w u)) j
    · intro i
      exact Fin.cases (motive:=fun j=>i.succ≠j→∀ u w,atoms i.succ u≠atoms j w)
        (fun _ u w=>bc i u w) (fun j h u w=>bb i j (fun e=>h (congrArg Fin.succ e)) u w) j
  have fsep i j : ∀ k,F i≠atoms j k := Fin.cases (motive:=fun j=>∀ k,F i≠atoms j k) (fc i) (fb i) j
  have αp t i : ∀ j,0≤α t i j := Fin.cases (motive:=fun i=>∀ j,0≤α t i j)
    (fun j=>le_of_lt (act.tp _ _)) (fun i j=>le_of_lt ((pb i).ap _ _)) i
  have αm t i : finSum (α t i)=1 := Fin.cases (motive:=fun i=>finSum (α t i)=1)
    (act.tm (σ t)) (fun i=>(pb i).am (τ t)) i
  have mass i : Ω i+coordSize (X i)=1 := Fin.cases (motive:=fun i=>Ω i+coordSize (X i)=1)
    head.mass (fun i=>(pb i).mass) i
  have xn i : dot (Hd i) head.val=0 := normal _ head.orthW head.orthE
    (fun j=>head.orthogonalPositiveCore (B j) (bg j) (bz j) (bc j) (l j) (lp j) (lz j)) i
  have NH i j : dot (Hd i) (X j)=0 := Fin.cases (motive:=fun j=>dot (Hd i) (X j)=0) (xn i) (xbH i) j
  have ND j : dot (v D) (X j)≤0 := Fin.cases (motive:=fun j=>dot (v D) (X j)≤0) (head.polar D dg dc dz) xbD j
  let U := fun t i=>coordinates (fun j=>Z (τ t) (atoms i j)) (α t i)
  let Rf := fun t i=>orthogonalResidual (fun j=>W (τ t) ((prep i).p j)) ((prep i).hp t) (U t i)
  have Wl i : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Rf t i) 0) (Ω i) :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Rf t i) 0) (Ω i))
      head.limW (fun i=>Lτ _ _ ((pb i).weightL)) i
  have Xl i j : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Rf t i) 0*Rf t i j) (X i j) :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Rf t i) 0*Rf t i j) (X i j))
      (head.limV j) (fun i=>Lτ _ _ ((pb i).valL j)) i
  rcases prepared_block_family_last_guard_routes (h:=n+6) (fun i=>ar i+1) (fun t=>W (τ t)) (fun t=>Z (τ t))
    o good (fun t=>s (τ t)) K S (fun t=>sp (τ t)) atoms goodA sep α αp αm prep F fg fsep
    (fun t i j h=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (τ t) _ _ (fg i) (fg j) (fun e=>h (fi e)))
    y (fun i j=>Lτ _ _ (yL i j)) Hd HdI (v D) dp HDo Ω X mass NH yH ND yD Wl Xl with
    ed|⟨i,β,bp,iz,rep,zs,fs⟩
  · exact ⟨⟨τ,ts,ar,atoms,goodA,sep,(fun i j k=>Ne.symm (fsep k i j)),α,αp,αm,ed⟩⟩
  · exact finish σ ss head prep i β bp iz rep (fun j ne=>(zs j ne).2.2) (fun j=>(fs j).2)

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
