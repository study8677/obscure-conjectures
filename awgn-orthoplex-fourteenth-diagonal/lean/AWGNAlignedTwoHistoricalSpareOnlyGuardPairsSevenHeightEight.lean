import AWGNAlignedHistoricalOpposedSpareTerminalSevenHeightEight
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
theorem aligned_two_historical_spare_only_guard_pairs_seven_height_eight {m n a b e h f : Nat} {base : List (CentroidBlock m)}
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
    (dim : e+h=5)
    (DI : CoordinateIndependent (joinVectors E T))
    (DW : ∀ i j,dot (W0 i) (joinVectors E T j)=0)
    (DA : ∀ i,dot (joinVectors E T i) PA.val=0)
    (DB : ∀ i,dot (joinVectors E T i) PB.val=0)
    (DD : ∀ i,dot (joinVectors E T i) (v D)=0)
    (DY : ∀ i j,dot (joinVectors E T i) (y j)=0)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (sp : ∀ t,0<s t)
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    let R' := R0.withExactScheduleSix L.σ time
    let τ := fun t=>L.σ (σ t)
    let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (L.θ (σ t))
    let V := fun t=>coordinates (fun i=>Z (τ t) (B i)) (R'.θ (σ t))
    let RA := fun t=>orthogonalResidual (fun j=>W (τ t) (PA.block.p j)) (PA.block.hp t) (U t)
    let RB := fun t=>orthogonalResidual (fun j=>W (τ t) (PB.block.p j)) (PB.block.hp t) (V t)
    let X : Fin 3→Fin (n+7)→R := Fin.cases PA.val (Fin.cases PB.val (fun _ : Fin 1=>v D))
    let Ω : Fin 3→R := Fin.cases PA.weight (Fin.cases PB.weight (fun _ : Fin 1=>0))
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z F (f+1)) ∨
    OneMacroTerminalSevenResidual base Z F (f+1) ∨
    (RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (RA t) (RB t)) K ∧
      (PlanePairSupport X Ω y 0 2 ∨ PlanePairSupport X Ω y 1 2)) := by
  intro R' τ U V RA RB X Ω
  rcases aligned_two_historical_spare_only_pairs_seven_height_eight L R0 time σ ss PA PB ag bg ai bi ba D dg dz da db DV F fg fi fa fb df y yl
    dim DI DW DA DB DD DY WL sp iw iv with win|done|⟨rel,i,j,ne,iz,jz,cancel,orth,oy⟩
  · exact Or.inl win
  · exact Or.inr (Or.inl done)
  rcases plane_pair_support_explicit X Ω y i j ne ⟨iz,jz,cancel,orth,oy⟩ with
    ⟨az,bz,cancel,orth,oy⟩|p|p
  · change PA.weight=0 at az
    change PB.weight=0 at bz
    change PositivePairCancellation PA.val PB.val at cancel
    obtain ⟨r,rp,eq⟩ := positive_pair_ratio cancel
    have opp : PA.val=(fun a=> -(r*PB.val a)) := by
      funext a
      have h := eq a
      grind only
    have nz (u : R) (x : Fin (n+7)→R) (z : u=0) (m : u+coordSize x=1) : ∃ j,x j≠0 := by
      apply Classical.byContradiction
      intro no
      have E : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>no ⟨j,e⟩))
      rw [z,E] at m
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m
      grind only
    have an := nz _ _ az PA.mass
    have bn := nz _ _ bz PB.mass
    have pos (x : Fin (n+7)→R) (xn : ∃ u,x u≠0) : 0<dot x x := by
      obtain ⟨u,nu⟩ := xn
      have h := AwgnFieldProjection.dot_self_nonneg x
      apply Classical.byContradiction
      intro e
      exact nu (AwgnFieldProjection.dot_self_eq_zero x (by grind only) u)
    let T0 := joinVectors E T
    let Head : Fin ((e+h)+1)→Fin (n+7)→R := Fin.cases PB.val T0
    have HI : CoordinateIndependent Head := independent_orthogonal_cons _ _ (pos _ bn) DI
      (fun i=>(dot_comm _ _).trans (DB i))
    have HW w i : dot (W0 w) (Head i)=0 :=
      Fin.cases (motive:=fun i=>dot (W0 w) (Head i)=0) (PB.orthW w) (DW w) i
    have H_D i : dot (Head i) (v D)=0 :=
      Fin.cases (motive:=fun i=>dot (Head i) (v D)=0) (orth 2 (by decide) (by decide)).2 DD i
    have H_Y i j : dot (Head i) (y j)=0 :=
      Fin.cases (motive:=fun i=>dot (Head i) (y j)=0) (oy j).2 (fun k=>DY k j) i
    exact Or.inr (Or.inl (aligned_historical_heads_opposed_with_spare_terminal_seven_height_eight L R0 time σ ss PA PB 0
      ag bg ai bi (fun i j=>Ne.symm (ba j i)) D dg dz da db sp WL iw iv r rp az bz opp an bn
      HI HW H_D (one_row_independent_of_positive _ (pos _ DV)) (by omega) F fg fa fb
      (fun i=>Ne.symm (df i)) y yl H_Y rel))
  · exact Or.inr (Or.inr ⟨rel,Or.inl p⟩)
  · exact Or.inr (Or.inr ⟨rel,Or.inr p⟩)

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
