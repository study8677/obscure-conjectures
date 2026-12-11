import AWGNStableGroupsAfterLastGuardSeven
import AWGNPreparedFamilyLastGuardRoutes
import AWGNThreeSimplexesSecondSingletonOnHeadClosed
import AWGNHistoryClosedByAllSpentAxes
import AWGNTwoHistoryCompactAlignment

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem disjoint_heads_last_guard_dichotomy_multi_seven {m n a b c f h e : Nat}
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (B : Fin (b+1)→CentroidBlock m) (bg : ∀ i,good (B i)) (bi : Function.Injective B)
    (ab : ∀ i j,A i≠B j)
    (arC : Fin c→Nat) (C : (k : Fin c)→Fin (arC k+1)→CentroidBlock m)
    (cg : ∀ k i,good (C k i)) (ca : ∀ k i j,C k i≠A j) (cb : ∀ k i j,C k i≠B j)
    (cc : ∀ k l,k≠l→∀ i j,C k i≠C l j)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R)
    (pc : ∀ k,SimplexCompactCovering W W0 Z o good (C k) s K S v id)
    (E : Fin h→Fin (n+7)→R) (V : Fin e→Fin (n+7)→R)
    (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
    (R0 : ActivatedSimplexGuards W Z o good s K H Q S G fr B V) (time : ∀ t,R0.σ t=L.σ t)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fc : ∀ i k j,F i≠C k j)
    (y : Fin f→Fin (n+7)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (Hd : Fin (n+6)→Fin (n+7)→R) (HI : CoordinateIndependent Hd)
    (D : CentroidBlock m) (dp : 0<dot (v D) (v D)) (orth : ∀ i,dot (Hd i) (v D)=0)
    (xcH : ∀ k i,dot (Hd i) (pc k).val=0) (yH : ∀ i j,dot (Hd i) (y j)=0)
    (xcD : ∀ k,dot (v D) (pc k).val≤0) (yD : ∀ i,dot (v D) (y i)≤0) :
    let R' := R0.withExactScheduleSix L.σ time
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    (∀ σ,StrictSteps σ→∀ P : HistoricalCompactOn L W0 ω v σ,∃ c:R,c≤0 ∧ P.val=(fun j=>c*v D j)) →
    (∀ σ,StrictSteps σ→∀ P : HistoricalCompactOn R' W0 ω v σ,∃ c:R,c≤0 ∧ P.val=(fun j=>c*v D j)) →
    (∀ (σ : Nat→Nat) (_ss : StrictSteps σ) (PA : HistoricalCompactOn L W0 ω v σ)
      (PB : HistoricalCompactOn R' W0 ω v σ),
      let χ := fun t=>L.σ (σ t)
      let ar : Fin (c+2)→Nat := Fin.cases a (Fin.cases b arC)
      let atoms : (i : Fin (c+2))→Fin (ar i+1)→CentroidBlock m :=
        Fin.cases (motive:=fun i=>Fin (ar i+1)→CentroidBlock m) A
          (Fin.cases (motive:=fun i=>Fin (ar i.succ+1)→CentroidBlock m) B C)
      let α : Nat→(i : Fin (c+2))→Fin (ar i+1)→R := fun t=>
        Fin.cases (motive:=fun i=>Fin (ar i+1)→R) (L.θ (σ t))
          (Fin.cases (motive:=fun i=>Fin (ar i.succ+1)→R) (R'.θ (σ t)) (fun k=>(pc k).α (χ t))
          )
      ∀ prep : ∀ i,PreparedBlockCrossBudget (fun t=>W (χ t)) (fun t=>Z (χ t)) o good (fun t=>s (χ t)) K S (atoms i) (fun t=>α t i),
      let M := fun t i=>coordinates (fun j=>Z (χ t) (atoms i j)) (α t i)
      let res := fun t i=>orthogonalResidual (fun j=>W (χ t) ((prep i).p j)) ((prep i).hp t) (M t i)
      let x : Fin (c+2)→Fin (n+7)→R := Fin.cases PA.val (Fin.cases PB.val (fun k=>(pc k).val))
      let Ω : Fin (c+2)→R := Fin.cases PA.weight (Fin.cases PB.weight (fun k=>(pc k).weight))
      ∀ (sel : Fin (c+2)) (β : R),0<β→Ω sel=0→x sel=(fun j=> -(β*v D j)) →
      (∀ i,i≠sel→∀ j,RealConverges (fun t=>res t i j) 0) →
      (∀ i j,RealConverges (fun t=>Z (χ t) (F i) j) 0) →
      Nonempty (StableGroupTargetWitness (c+2) good Z F)) →
    Nonempty (StableGroupTargetWitness (c+2) good Z F) := by
  intro R' inv iw iv leftRay rightRay finish
  obtain ⟨σ,ss,⟨PA⟩,⟨PB⟩⟩ := two_histories_compact_on_common_tail L R' WL ag ai bg bi sp ω v iw iv
  let χ := fun t=>L.σ (σ t)
  have cs : StrictSteps χ := strict_steps_compose_sequences L.σ σ L.ss ss
  let Lχ := fun (X : Nat→R) (r : R) (h : RealConverges X r)=>limit_along_strict_steps X r h χ cs
  let ar : Fin (c+2)→Nat := Fin.cases a (Fin.cases b arC)
  let atoms : (i : Fin (c+2))→Fin (ar i+1)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (ar i+1)→CentroidBlock m) A
      (Fin.cases (motive:=fun i=>Fin (ar i.succ+1)→CentroidBlock m) B C)
  let α : Nat→(i : Fin (c+2))→Fin (ar i+1)→R := fun t=>
    Fin.cases (motive:=fun i=>Fin (ar i+1)→R) (L.θ (σ t))
      (Fin.cases (motive:=fun i=>Fin (ar i.succ+1)→R) (R'.θ (σ t)) (fun k=>(pc k).α (χ t)))
  let prep : ∀ i,PreparedBlockCrossBudget (fun t=>W (χ t)) (fun t=>Z (χ t)) o good (fun t=>s (χ t)) K S (atoms i) (fun t=>α t i) :=
    Fin.cases (motive:=fun i=>PreparedBlockCrossBudget _ _ o good _ K S (atoms i) (fun t=>α t i))
      PA.block (Fin.cases (motive:=fun i=>PreparedBlockCrossBudget _ _ o good _ K S (atoms i.succ) (fun t=>α t i.succ))
        PB.block (fun k=>((pc k).rebase χ cs).asCrossBudget (fun t=>sp (χ t))))
  let M := fun t i=>coordinates (fun j=>Z (χ t) (atoms i j)) (α t i)
  let res := fun t i=>orthogonalResidual (fun j=>W (χ t) ((prep i).p j)) ((prep i).hp t) (M t i)
  let x : Fin (c+2)→Fin (n+7)→R := Fin.cases PA.val (Fin.cases PB.val (fun k=>(pc k).val))
  let Ω : Fin (c+2)→R := Fin.cases PA.weight (Fin.cases PB.weight (fun k=>(pc k).weight))
  have sg i : ∀ j,good (atoms i j) := Fin.cases (motive:=fun i=>∀ j,good (atoms i j))
    ag (Fin.cases (motive:=fun i=>∀ j,good (atoms i.succ j)) bg cg) i
  have ds : ∀ i j,i≠j→∀ u w,atoms i u≠atoms j w := by
    intro i j
    refine Fin.cases (motive:=fun i=>i≠j→∀ u w,atoms i u≠atoms j w) ?_ ?_ i
    · exact Fin.cases (motive:=fun j=>0≠j→∀ u w,atoms 0 u≠atoms j w)
        (fun e=>(e rfl).elim) (Fin.cases (motive:=fun j=>0≠j.succ→∀ u w,atoms 0 u≠atoms j.succ w)
          (fun _=>ab) (fun k _ u w=>Ne.symm (ca k w u))) j
    · intro i
      refine Fin.cases (motive:=fun j=>i.succ≠j→∀ u w,atoms i.succ u≠atoms j w) ?_ ?_ j
      · exact Fin.cases (motive:=fun i=>i.succ≠0→∀ u w,atoms i.succ u≠atoms 0 w)
          (fun _ u w=>Ne.symm (ab w u)) (fun k _=>ca k) i
      · intro j h
        revert h
        refine Fin.cases (motive:=fun i=>i.succ≠j.succ→∀ u w,atoms i.succ u≠atoms j.succ w) ?_ ?_ i
        · exact Fin.cases (motive:=fun j=>(0:Fin (c+1)).succ≠j.succ→∀ u w,atoms ((0:Fin (c+1)).succ) u≠atoms j.succ w)
            (fun e=>(e rfl).elim) (fun k _ u w=>Ne.symm (cb k w u)) j
        · intro i
          exact Fin.cases (motive:=fun j=>i.succ.succ≠j.succ→∀ u w,atoms i.succ.succ u≠atoms j.succ w)
            (fun _=>cb i) (fun j h=>cc i j (fun e=>h (congrArg (fun t : Fin c=>t.succ.succ) e))) j
  have fsep i j : ∀ k,F i≠atoms j k := Fin.cases (motive:=fun j=>∀ k,F i≠atoms j k)
    (fa i) (Fin.cases (motive:=fun j=>∀ k,F i≠atoms j.succ k) (fb i) (fc i)) j
  have αp t i : ∀ j,0≤α t i j := Fin.cases (motive:=fun i=>∀ j,0≤α t i j)
    (fun j=>le_of_lt (L.tp _ _)) (Fin.cases (motive:=fun i=>∀ j,0≤α t i.succ j)
      (fun j=>le_of_lt (R'.tp _ _)) (fun k j=>le_of_lt ((pc k).ap _ _))) i
  have αm t i : finSum (α t i)=1 := Fin.cases (motive:=fun i=>finSum (α t i)=1)
    (L.tm _) (Fin.cases (motive:=fun i=>finSum (α t i.succ)=1) (R'.tm _) (fun k=>(pc k).am _)) i
  have m i : Ω i+coordSize (x i)=1 := Fin.cases (motive:=fun i=>Ω i+coordSize (x i)=1)
    PA.mass (Fin.cases (motive:=fun i=>Ω i.succ+coordSize (x i.succ)=1) PB.mass (fun k=>(pc k).mass)) i
  have wL i : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t i) 0) (Ω i) :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t i) 0) (Ω i))
      PA.limW (Fin.cases (motive:=fun i=>RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t i.succ) 0) (Ω i.succ))
        PB.limW (fun k=>Lχ _ _ (pc k).weightL)) i
  have xL i j : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t i) 0*res t i j) (x i j) :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t i) 0*res t i j) (x i j))
      (PA.limV j) (Fin.cases (motive:=fun i=>RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t i.succ) 0*res t i.succ j) (x i.succ j))
        (PB.limV j) (fun k=>Lχ _ _ ((pc k).valL j))) i
  obtain ⟨a',ap,ar'⟩ := leftRay σ ss PA
  obtain ⟨b',bp,br'⟩ := rightRay σ ss PB
  have ax i : dot (Hd i) PA.val=0 := by rw [ar',dot_scale_right_real,orth,AwgnFieldToolkit.mul_zero]
  have bx i : dot (Hd i) PB.val=0 := by rw [br',dot_scale_right_real,orth,AwgnFieldToolkit.mul_zero]
  have axD : dot (v D) PA.val≤0 := by
    rw [ar',dot_scale_right_real]
    have h := AwgnFieldToolkit.mul_nonneg (show 0≤ -a' by grind only) (le_of_lt dp)
    grind only
  have bxD : dot (v D) PB.val≤0 := by
    rw [br',dot_scale_right_real]
    have h := AwgnFieldToolkit.mul_nonneg (show 0≤ -b' by grind only) (le_of_lt dp)
    grind only
  have nx i j : dot (Hd i) (x j)=0 := Fin.cases (motive:=fun j=>dot (Hd i) (x j)=0) (ax i)
    (Fin.cases (motive:=fun j=>dot (Hd i) (x j.succ)=0) (bx i) (fun k=>xcH k i)) j
  have px j : dot (v D) (x j)≤0 := Fin.cases (motive:=fun j=>dot (v D) (x j)≤0) axD
    (Fin.cases (motive:=fun j=>dot (v D) (x j.succ)≤0) bxD xcD) j
  rcases prepared_block_family_last_guard_routes (h:=n+6) (fun i=>ar i+1)
    (fun t=>W (χ t)) (fun t=>Z (χ t)) o good (fun t=>s (χ t)) K S (fun t=>sp (χ t)) atoms sg ds α αp αm prep F fg fsep
    (fun t i j h=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (χ t) _ _ (fg i) (fg j) (fun e=>h (fi e)))
    y (fun i j=>Lχ _ _ (yL i j)) Hd HI (v D) dp orth Ω x m nx yH px yD wL xL with
    win|⟨i,β,pos,iz,rep,nZ,fZ⟩
  · exact ⟨⟨χ,cs,ar,atoms,sg,ds,(fun i j k=>Ne.symm (fsep k i j)),α,αp,αm,win⟩⟩
  · exact finish σ ss PA PB prep i β pos iz rep (fun j ne=>(nZ j ne).2.2) (fun j=>(fZ j).2)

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
