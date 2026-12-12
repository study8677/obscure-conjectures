import AWGNAlignedTwoHistoricalSpareOnlyGuardPairsSevenHeightEight
import AWGNAlignedHistoricalAbsorbGuardTerminalSevenHeightEight
import AWGNAlignedTwoHistoricalSpareOnlyPairsSevenHeightEight
import AWGNThreeRayPairsExplicit
import AWGNTwelfthMixedCircuitCanonicalSupports
import AWGNIndependentOrthogonalCons
import AWGNAlignedTwoHistoricalSpareCodimTwoSeven
import AWGNAlignedTwoHistoryArbitraryArityNoSpareLineSeven
import AWGNPreparedFamilyRelativeScores
import AWGNThreeRayPlaneCircuit
import AWGNAppendGuardFamilySizedWitness

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 25000000 in
theorem aligned_two_historical_spare_complete_seven_height_eight {m n a b e h f : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin (a+1)→CentroidBlock m} {B : Fin (b+1)→CentroidBlock m}
    {E : Fin e→Fin (n+7)→R} {T : Fin h→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B T)
    (time : ∀ t,R0.σ t=L.σ t)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (PA : HistoricalCompactOn L W0 ω v σ)
    (PB : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (ag : ∀ i,A i∈base) (bg : ∀ i,B i∈base) (ai : Function.Injective A) (bi : Function.Injective B)
    (ba : ∀ i j,B i≠A j)
    (D : CentroidBlock m) (dg : D∈base) (dz : ω D=0)
    (da : ∀ i,D≠A i) (db : ∀ i,D≠B i)
    (DV : ∃ j,v D j≠0)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (df : ∀ i,D≠F i)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (K0 : 0≤K) (EI : CoordinateIndependent E) (TI : CoordinateIndependent T)
    (ET : ∀ i j,dot (E i) (T j)=0)
    (dim : e+h=5)
    (DI : CoordinateIndependent (joinVectors E T))
    (DW : ∀ i j,dot (W0 i) (joinVectors E T j)=0)
    (DA : ∀ i,dot (joinVectors E T i) PA.val=0)
    (DB : ∀ i,dot (joinVectors E T i) PB.val=0)
    (DD : ∀ i,dot (joinVectors E T i) (v D)=0)
    (DY : ∀ i j,dot (joinVectors E T i) (y j)=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (sp : ∀ t,0<s t)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (crossA : ∀ {δ : Nat→Nat} (_ : StrictSteps δ) {α : Nat→Fin ((a+1)+1)→R}
      (_ : ∀ t i,0≤α t i) (_ : ∀ t,finSum (α t)=1) {u : R} {x : Fin (n+7)→R},
      PhysicalCompactTrace fr (appendReservedOwner A D) (joinVectors E (fun _ : Fin 1=>v D)) W0 ω v
        (fun t=>L.σ (σ (δ t))) α u x → ∀ j,dot (T j) x=0)
    (crossB : ∀ {δ : Nat→Nat} (_ : StrictSteps δ) {α : Nat→Fin ((b+1)+1)→R}
      (_ : ∀ t i,0≤α t i) (_ : ∀ t,finSum (α t)=1) {u : R} {x : Fin (n+7)→R},
      PhysicalCompactTrace fr (appendReservedOwner B D) (joinVectors T (fun _ : Fin 1=>v D)) W0 ω v
        (fun t=>L.σ (σ (δ t))) α u x → ∀ j,dot (E j) x=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z F (f+1)) ∨
    OneMacroTerminalSevenResidual base Z F (f+1) := by
  let R' := R0.withExactScheduleSix L.σ time
  have time' (t : Nat) : R'.σ t=L.σ t := rfl
  let X : Fin 3→Fin (n+7)→R := Fin.cases PA.val (Fin.cases PB.val (fun _ : Fin 1=>v D))
  let Ω : Fin 3→R := Fin.cases PA.weight (Fin.cases PB.weight (fun _ : Fin 1=>0))
  have dpos : 0<dot (v D) (v D) := by
    obtain ⟨i,ne⟩ := DV
    have h := AwgnFieldProjection.dot_self_nonneg (v D)
    apply Classical.byContradiction
    intro e
    exact ne (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) i)
  have EW i j : dot (W0 i) (E j)=0 := by simpa only [joinVectors,Fin.addCases_left] using DW i (Fin.castAdd h j)
  have TW i j : dot (W0 i) (T j)=0 := by simpa only [joinVectors,Fin.addCases_right] using DW i (Fin.natAdd e j)
  have ED i : dot (E i) (v D)=0 := by simpa only [joinVectors,Fin.addCases_left] using DD (Fin.castAdd h i)
  have TD i : dot (T i) (v D)=0 := by simpa only [joinVectors,Fin.addCases_right] using DD (Fin.natAdd e i)
  have EY i j : dot (E i) (y j)=0 := by simpa only [joinVectors,Fin.addCases_left] using DY (Fin.castAdd h i) j
  have TY i j : dot (T i) (y j)=0 := by simpa only [joinVectors,Fin.addCases_right] using DY (Fin.natAdd e i) j
  have EB i : dot (E i) PB.val=0 := by simpa only [joinVectors,Fin.addCases_left] using DB (Fin.castAdd h i)
  have TA i : dot (T i) PA.val=0 := by simpa only [joinVectors,Fin.addCases_right] using DA (Fin.natAdd e i)
  rcases aligned_two_historical_spare_only_guard_pairs_seven_height_eight L R0 time σ ss PA PB ag bg ai bi ba D dg dz da db DV
    F fg fi fa fb df y yl dim DI DW DA DB DD DY WL sp iw iv with win|one|⟨_,p⟩
  · exact Or.inl win
  · exact Or.inr (Or.inr one)
  have absorb (u : Fin (n+7)→R) (p : PositivePairCancellation u (v D)) :
      ∃ β:R,0<β ∧ u=(fun j=> -(β*v D j)) := by
    obtain ⟨β,βp,eq⟩ := positive_pair_ratio p
    exact ⟨β,βp,funext (fun j=>by have H:=eq j;grind only)⟩
  have done : Nonempty (TwoMacroSubtargetWitness base Z F (f+1)) ∨ OneMacroTerminalSevenResidual base Z F (f+1) := by
    change PlanePairSupport X Ω y 0 2 ∨ PlanePairSupport X Ω y 1 2 at p
    rcases p with ⟨z,_,c,cy,oy⟩|⟨z,_,c,cy,oy⟩
    · obtain ⟨β,βp,opp⟩ := absorb PA.val c
      exact aligned_historical_absorb_guard_terminal_seven_height_eight L R' time' σ ss PA PB (by omega) ag bg ai bi ba
        D dg dz da db dpos F fg fi fa fb df y yl dim EI TI ET EW TW ED TD EY TY
        (fun j=>(oy j).2) EB (cy 1 (by decide) (by decide)).2 WL K0 sp iw iv β βp z opp crossA
    · obtain ⟨β,βp,opp⟩ := absorb PB.val c
      exact aligned_historical_absorb_guard_terminal_seven_height_eight R' L (fun t=>(time' t).symm) σ ss PB PA (by omega) bg ag bi ai
        (fun i j=>Ne.symm (ba j i)) D dg dz db da dpos F fg fi fb fa df y yl (by omega) TI EI
        (fun i j=>(dot_comm _ _).trans (ET j i)) TW EW TD ED TY EY
        (fun j=>(oy j).2) TA (cy 0 (by decide) (by decide)).2 WL K0 sp iw iv β βp z opp crossB
  exact Or.inr done

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
