import AWGNPreparedBlockFamilyNormalLine
import AWGNThreeGroupSubtargetWitness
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
theorem aligned_disjoint_histories_normal_line_six {m n a b c f h e : Nat}
    (W : Nat→Fin n→Fin (n+6)→R) (W0 : Fin n→Fin (n+6)→R)
    (Z : Nat→CentroidBlock m→Fin (n+6)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin (a+1)→CentroidBlock m) (ag : ∀ i,good (A i))
    (B : Fin (b+1)→CentroidBlock m) (bg : ∀ i,good (B i))
    (ab : ∀ i j,A i≠B j)
    (C : Fin (c+1)→CentroidBlock m) (cg : ∀ i,good (C i)) (ca : ∀ i j,C i≠A j) (cb : ∀ i j,C i≠B j)
    (v : CentroidBlock m→Fin (n+6)→R) (ω : CentroidBlock m→R)
    (pc : SimplexCompactCovering W W0 Z o good C s K S v id)
    (E : Fin h→Fin (n+6)→R) (V : Fin e→Fin (n+6)→R)
    (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
    (R0 : ActivatedSimplexGuards W Z o good s K H Q S G fr B V) (time : ∀ t,R0.σ t=L.σ t)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fc : ∀ i j,F i≠C j)
    (y : Fin f→Fin (n+6)→R) (yL : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (E5 : Fin 5→Fin (n+6)→R) (WI : CoordinateIndependent W0) (EI : CoordinateIndependent E5)
    (WE : ∀ i j,dot (W0 i) (E5 j)=0)
    (pcE : ∀ i,dot (E5 i) pc.val=0)
    (yW : ∀ i j,dot (W0 j) (y i)=0) (yE : ∀ i j,dot (E5 j) (y i)=0)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (PA : HistoricalCompactOn L W0 ω v σ)
    (PB : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (PAE : ∀ i,dot (E5 i) PA.val=0)
    (PBE : ∀ i,dot (E5 i) PB.val=0) :
    let R' := R0.withExactScheduleSix L.σ time
    let χ := fun t=>L.σ (σ t)
    let ar : Fin 3→Nat := Fin.cases a (Fin.cases b (fun _ : Fin 1=>c))
    let atoms : (i : Fin 3)→Fin (ar i+1)→CentroidBlock m :=
      Fin.cases (motive:=fun i=>Fin (ar i+1)→CentroidBlock m) A
        (Fin.cases (motive:=fun i=>Fin (ar i.succ+1)→CentroidBlock m) B (fun _=>C))
    let α : Nat→(i : Fin 3)→Fin (ar i+1)→R := fun t=>
      Fin.cases (motive:=fun i=>Fin (ar i+1)→R) (L.θ (σ t))
        (Fin.cases (motive:=fun i=>Fin (ar i.succ+1)→R) (R'.θ (σ t)) (fun _=>pc.α (χ t)))
    let cs : StrictSteps χ := strict_steps_compose_sequences L.σ σ L.ss ss
    let prep : ∀ i,PreparedBlockCrossBudget (fun t=>W (χ t)) (fun t=>Z (χ t)) o good (fun t=>s (χ t)) K S (atoms i) (fun t=>α t i) :=
      Fin.cases (motive:=fun i=>PreparedBlockCrossBudget _ _ o good _ K S (atoms i) (fun t=>α t i))
        PA.block (Fin.cases (motive:=fun i=>PreparedBlockCrossBudget _ _ o good _ K S (atoms i.succ) (fun t=>α t i.succ))
          PB.block (fun _=>(pc.rebase χ cs).asCrossBudget (fun t=>sp (χ t))))
    let M := fun t i=>coordinates (fun j=>Z (χ t) (atoms i j)) (α t i)
    let res := fun t i=>orthogonalResidual (fun j=>W (χ t) ((prep i).p j)) ((prep i).hp t) (M t i)
    let x : Fin 3→Fin (n+6)→R := Fin.cases PA.val (Fin.cases PB.val (fun _ : Fin 1=>pc.val))
    let Ω : Fin 3→R := Fin.cases PA.weight (Fin.cases PB.weight (fun _ : Fin 1=>pc.weight))
    Nonempty (ThreeGroupSubtargetWitness good Z F) ∨
    ∃ (i j : Fin 3),i≠j ∧ Ω i=0 ∧ Ω j=0 ∧
      (∃ r:R,0<r ∧ ∀ a,x i a+r*x j a=0) ∧
      RelativeScoreTail (fun t=>dot (M t i) (M t j)) (fun t=>dot (res t i) (res t j)) K ∧
      (∀ k,k≠i→k≠j→0<Ω k ∧ x k=(fun _=>0) ∧ ∀ a,RealConverges (fun t=>res t k a) 0) ∧
      (∀ u,y u=(fun _=>0) ∧ ∀ a,RealConverges (fun t=>Z (χ t) (F u) a) 0) := by
  intro R'
  let χ := fun t=>L.σ (σ t)
  have cs : StrictSteps χ := strict_steps_compose_sequences L.σ σ L.ss ss
  let Lχ := fun (X : Nat→R) (r : R) (h : RealConverges X r)=>limit_along_strict_steps X r h χ cs
  let ar : Fin 3→Nat := Fin.cases a (Fin.cases b (fun _ : Fin 1=>c))
  let atoms : (i : Fin 3)→Fin (ar i+1)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (ar i+1)→CentroidBlock m) A
      (Fin.cases (motive:=fun i=>Fin (ar i.succ+1)→CentroidBlock m) B (fun _=>C))
  let α : Nat→(i : Fin 3)→Fin (ar i+1)→R := fun t=>
    Fin.cases (motive:=fun i=>Fin (ar i+1)→R) (L.θ (σ t))
      (Fin.cases (motive:=fun i=>Fin (ar i.succ+1)→R) (R'.θ (σ t)) (fun _=>pc.α (χ t)))
  let prep : ∀ i,PreparedBlockCrossBudget (fun t=>W (χ t)) (fun t=>Z (χ t)) o good (fun t=>s (χ t)) K S (atoms i) (fun t=>α t i) :=
    Fin.cases (motive:=fun i=>PreparedBlockCrossBudget _ _ o good _ K S (atoms i) (fun t=>α t i))
      PA.block (Fin.cases (motive:=fun i=>PreparedBlockCrossBudget _ _ o good _ K S (atoms i.succ) (fun t=>α t i.succ))
        PB.block (fun _=>(pc.rebase χ cs).asCrossBudget (fun t=>sp (χ t))))
  let M := fun t i=>coordinates (fun j=>Z (χ t) (atoms i j)) (α t i)
  let res := fun t i=>orthogonalResidual (fun j=>W (χ t) ((prep i).p j)) ((prep i).hp t) (M t i)
  let x : Fin 3→Fin (n+6)→R := Fin.cases PA.val (Fin.cases PB.val (fun _ : Fin 1=>pc.val))
  let Ω : Fin 3→R := Fin.cases PA.weight (Fin.cases PB.weight (fun _ : Fin 1=>pc.weight))
  have sg i : ∀ j,good (atoms i j) := Fin.cases (motive:=fun i=>∀ j,good (atoms i j))
    ag (Fin.cases (motive:=fun i=>∀ j,good (atoms i.succ j)) bg (fun _=>cg)) i
  have ds : ∀ i j,i≠j→∀ u w,atoms i u≠atoms j w := by
    intro i j
    refine Fin.cases (motive:=fun i=>i≠j→∀ u w,atoms i u≠atoms j w) ?_ ?_ i
    · exact Fin.cases (motive:=fun j=>0≠j→∀ u w,atoms 0 u≠atoms j w)
        (fun e=>(e rfl).elim) (Fin.cases (motive:=fun j=>0≠j.succ→∀ u w,atoms 0 u≠atoms j.succ w)
          (fun _=>ab) (fun _ _ u w=>Ne.symm (ca w u))) j
    · intro i
      refine Fin.cases (motive:=fun j=>i.succ≠j→∀ u w,atoms i.succ u≠atoms j w) ?_ ?_ j
      · exact Fin.cases (motive:=fun i=>i.succ≠0→∀ u w,atoms i.succ u≠atoms 0 w)
          (fun _ u w=>Ne.symm (ab w u)) (fun _ _=>ca) i
      · intro j h
        revert h
        refine Fin.cases (motive:=fun i=>i.succ≠j.succ→∀ u w,atoms i.succ u≠atoms j.succ w) ?_ ?_ i
        · exact Fin.cases (motive:=fun j=>(0:Fin 2).succ≠j.succ→∀ u w,atoms ((0:Fin 2).succ) u≠atoms j.succ w)
            (fun e=>(e rfl).elim) (fun _ _ u w=>Ne.symm (cb w u)) j
        · intro i
          exact Fin.cases (motive:=fun j=>i.succ.succ≠j.succ→∀ u w,atoms i.succ.succ u≠atoms j.succ w)
            (fun _=>cb) (fun j h=>(h (congrArg (fun t : Fin 1=>t.succ.succ) (Subsingleton.elim i j))).elim) j
  have fsep i j : ∀ k,F i≠atoms j k := Fin.cases (motive:=fun j=>∀ k,F i≠atoms j k)
    (fa i) (Fin.cases (motive:=fun j=>∀ k,F i≠atoms j.succ k) (fb i) (fun _=>fc i)) j
  have αp t i : ∀ j,0≤α t i j := Fin.cases (motive:=fun i=>∀ j,0≤α t i j)
    (fun j=>le_of_lt (L.tp _ _)) (Fin.cases (motive:=fun i=>∀ j,0≤α t i.succ j)
      (fun j=>le_of_lt (R'.tp _ _)) (fun _ j=>le_of_lt (pc.ap _ _))) i
  have αm t i : finSum (α t i)=1 := Fin.cases (motive:=fun i=>finSum (α t i)=1)
    (L.tm _) (Fin.cases (motive:=fun i=>finSum (α t i.succ)=1) (R'.tm _) (fun _=>pc.am _)) i
  have m i : Ω i+coordSize (x i)=1 := Fin.cases (motive:=fun i=>Ω i+coordSize (x i)=1)
    PA.mass (Fin.cases (motive:=fun i=>Ω i.succ+coordSize (x i.succ)=1) PB.mass (fun _=>pc.mass)) i
  have wL i : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t i) 0) (Ω i) :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t i) 0) (Ω i))
      PA.limW (Fin.cases (motive:=fun i=>RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t i.succ) 0) (Ω i.succ))
        PB.limW (fun _=>Lχ _ _ pc.weightL)) i
  have xL i j : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t i) 0*res t i j) (x i j) :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t i) 0*res t i j) (x i j))
      (PA.limV j) (Fin.cases (motive:=fun i=>RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t i.succ) 0*res t i.succ j) (x i.succ j))
        (PB.limV j) (fun _=>Lχ _ _ (pc.valL j))) i
  have xx i j : dot (W0 j) (x i)=0 := Fin.cases (motive:=fun i=>dot (W0 j) (x i)=0)
    (PA.orthW j) (Fin.cases (motive:=fun i=>dot (W0 j) (x i.succ)=0) (PB.orthW j) (fun _=>pc.Wval j)) i
  have nx i j : dot (E5 j) (x i)=0 := Fin.cases (motive:=fun i=>dot (E5 j) (x i)=0)
    (PAE j) (Fin.cases (motive:=fun i=>dot (E5 j) (x i.succ)=0) (PBE j) (fun _=>pcE j)) i
  rcases prepared_block_family_normal_line_routes (fun i=>ar i+1) (fun t=>W (χ t)) (fun t=>Z (χ t))
    o good (fun t=>s (χ t)) K S (fun t=>sp (χ t)) atoms sg ds α αp αm prep F fg fsep
    (fun t i j h=>fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (χ t) _ _ (fg i) (fg j) (fun e=>h (fi e)))
    y (fun i j=>Lχ _ _ (yL i j)) W0 E5 WI EI WE Ω x m xx yW nx yE (by omega) wL xL with done|rest
  · exact Or.inl ⟨⟨χ,cs,ar,atoms,sg,ds,(fun i j k=>Ne.symm (fsep k i j)),α,αp,αm,done⟩⟩
  · exact Or.inr rest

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
