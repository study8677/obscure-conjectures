import AWGNPreparedFamilyPrependLineWithGuard
import AWGNPreparedFamilyPrependFullSpan
import AWGNIndependentOrthogonalCons
import AWGNAnyOrthogonalThreeFamilyFullSpanSeven
import AWGNHistoryOneRetainedFinalPlaneSeven
import AWGNTwoAlignedHistoricalOpposedRetune
import AWGNThreeRayPairsExplicit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 35000000 in
theorem aligned_two_history_cover_guard_line_seven {m n a b c e h f : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin (a+1)→CentroidBlock m} {B : Fin (b+1)→CentroidBlock m}
    {E : Fin e→Fin (n+7)→R} {D : Fin h→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B D)
    (time : ∀ t,R0.σ t=L.σ t)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (PA : HistoricalCompactOn L W0 ω v σ)
    (PB : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (ag : ∀ i,A i∈base) (bg : ∀ i,B i∈base)
    (ba : ∀ i j,B i≠A j)
    (C : Fin (c+1)→CentroidBlock m) (cg : ∀ i,C i∈base)
    (ca : ∀ i j,C i≠A j) (cb : ∀ i j,C i≠B j)
    (PC : SimplexCompactCovering W W0 Z o (fun D=>D∈base) C s K S v id)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fc : ∀ i j,F i≠C j)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (Gd : CentroidBlock m) (gd : Gd∈base) (gA : ∀ a,Gd≠A a) (gB₀ : ∀ a,Gd≠B a) (gC : ∀ a,Gd≠C a)
    (gF : ∀ a,Gd≠F a)
    (N' : Fin (n+6)→Fin (n+7)→R) (ni : CoordinateIndependent N')
    (DA : ∀ i,dot (N' i) PA.val=0) (DB : ∀ i,dot (N' i) PB.val=0) (DC : ∀ i,dot (N' i) PC.val=0)
    (DY : ∀ i j,dot (N' i) (y j)=0) (DG : ∀ i,dot (N' i) (v Gd)=0)
    (gn : ∃ i,v Gd i≠0)
    (sp : ∀ t,0<s t)
    (dw : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t Gd) 0) 0)
    (dl : ∀ i,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t Gd) 0*Z t Gd i) (v Gd i)) :
    let p : Fin 3→Fin (n+7)→R := Fin.cases PA.val (Fin.cases PB.val (fun _ : Fin 1=>PC.val))
    let g : Fin 3→R := Fin.cases PA.weight (Fin.cases PB.weight (fun _ : Fin 1=>PC.weight))
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z F (3+f)) ∨
    ∃ i : Fin 3,g i=0 ∧ ∃ r:R,0<r ∧ (∀ a,p i a+r*v Gd a=0) ∧
      (∀ j,j≠i→dot (v Gd) (p j)=0 ∧ 0<g j ∧ p j=(fun _=>0)) ∧
      (∀ j,dot (v Gd) (y j)=0 ∧ y j=(fun _=>0)) := by
  classical
  let good := fun D=>D∈base
  let R' := R0.withExactScheduleSix L.σ time
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let Lτ := fun (X : Nat→R) (c : R) (h : RealConverges X c)=>limit_along_strict_steps X c h τ ts
  let α := fun t=>L.θ (σ t)
  let β := fun t=>R'.θ (σ t)
  let pc := PC.rebase τ ts
  let Qp := pc.asPrepared (fun t=>sp (τ t))
  let FF : Fin (f+1)→CentroidBlock m := Fin.cases Gd F
  have fg' j : FF j∈base := Fin.cases (motive:=fun a=>FF a∈base) gd fg j
  have fi' : Function.Injective FF := by
    intro a b e
    rcases Fin.eq_zero_or_eq_succ a with rfl|⟨a,rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl|⟨b,rfl⟩
    · rfl
    · exact (gF b e).elim
    · exact (gF a e.symm).elim
    · exact congrArg Fin.succ (fi e)
  have cap t i j (ne : i≠j) : dot (Z (τ t) (FF i)) (Z (τ t) (FF j))≤K :=
    fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (fg' i) (fg' j) (fun eq=>ne (fi' eq))
  have Hn (w : R) (p : Fin (n+7)→R) (mass : w + coordSize p = 1) (wz : w=0) :
      ∃ i,p i≠0 := by
    apply Classical.byContradiction
    intro no
    have z : p=(fun _=>0) := funext (fun i=>Classical.byContradiction (fun e=>no ⟨i,e⟩))
    rw [wz,z] at mass
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mass
    grind only
  let ar : Fin 2→Nat := Fin.cases b (fun _ : Fin 1=>c)
  let B' : (i : Fin 2)→Fin (ar i+1)→CentroidBlock m := Fin.cases B (fun _=>C)
  let β' (t : Nat) : (i : Fin 2)→Fin (ar i+1)→R := Fin.cases (β t) (fun _=>pc.α t)
  let H' (i : Fin 2) : PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good
      (fun t=>s (τ t)) K S (B' i) (fun t=>β' t i) :=
    Fin.cases (motive:=fun i=>PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good
      (fun t=>s (τ t)) K S (B' i) (fun t=>β' t i)) PB.block (fun _=>Qp) i
  have gB i : ∀ u,good (B' i u) := Fin.cases (motive:=fun i=>∀ u,good (B' i u)) bg (fun _=>cg) i
  have aB i : ∀ u v,A u≠B' i v := Fin.cases (motive:=fun i=>∀ u v,A u≠B' i v)
    (fun u v=>Ne.symm (ba v u)) (fun _ u v=>Ne.symm (ca v u)) i
  have bB i : ∀ j,i≠j→∀ u v,B' i u≠B' j v := by
    refine Fin.cases (motive:=fun i=>∀ j,i≠j→∀ u v,B' i u≠B' j v) ?_ ?_ i
    · intro j
      exact Fin.cases (motive:=fun j=>0≠j→∀ u v,B' 0 u≠B' j v)
        (fun no=>False.elim (no rfl)) (fun _ _ u v=>Ne.symm (cb v u)) j
    · intro i j
      exact Fin.cases (motive:=fun j=>i.succ≠j→∀ u v,B' i.succ u≠B' j v)
        (fun _=>cb) (fun j ne=>False.elim (ne (congrArg Fin.succ (Subsingleton.elim i j)))) j
  have pB t i : ∀ u,0≤β' t i u := Fin.cases (motive:=fun i=>∀ u,0≤β' t i u)
    (fun u=>le_of_lt (R'.tp (σ t) u)) (fun _ u=>le_of_lt (pc.ap t u)) i
  have mB t i : finSum (β' t i)=1 := Fin.cases (motive:=fun i=>finSum (β' t i)=1)
    (R'.tm (σ t)) (fun _=>pc.am t) i
  have fB i j : ∀ u,F i≠B' j u := Fin.cases (motive:=fun j=>∀ u,F i≠B' j u)
    (fb i) (fun _=>fc i) j
  let p : Fin 2→Fin (n+7)→R := Fin.cases PB.val (fun _=>pc.val)
  let g : Fin 2→R := Fin.cases PB.weight (fun _=>pc.weight)
  have pn i : g i=0→∃ j,p i j≠0 := Fin.cases (motive:=fun i=>g i=0→∃ j,p i j≠0)
    (Hn _ _ PB.mass) (fun _=>physical_covering_val_nonzero_of_weight_zero pc) i
  have pN i j : dot (N' j) (p i)=0 := Fin.cases (motive:=fun i=>dot (N' j) (p i)=0)
    (DB j) (fun _=>DC j) i
  let V := fun t i=>coordinates (fun u=>Z (τ t) (B' i u)) (β' t i)
  let V' := fun t i=>orthogonalResidual (fun j=>W (τ t) ((H' i).p j)) ((H' i).hp t) (V t i)
  let vw := fun t i=>compactSiteWeight (fun _ : Fin 1=>V' t i) 0
  have gw i : RealConverges (fun t=>vw t i) (g i) :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>vw t i) (g i)) PB.limW (fun _=>pc.weightL) i
  have pv i j : RealConverges (fun t=>vw t i*V' t i j) (p i j) :=
    Fin.cases (motive:=fun i=>RealConverges (fun t=>vw t i*V' t i j) (p i j)) (PB.limV j) (fun _=>pc.valL j) i
  have dgB i : ∀ a,Gd≠B' i a := Fin.cases (motive:=fun i=>∀ a,Gd≠B' i a) gB₀ (fun _=>gC) i
  exact prepared_family_prepend_line_with_guard ar W Z o good s K S τ ts (fun t=>sp (τ t))
    A ag B' gB aB bB α β' (fun t u=>le_of_lt (L.tp (σ t) u)) (fun t=>L.tm (σ t))
    pB mB PA.block H' F fg fa fB Gd gd gA dgB gF cap PA.val PA.weight (Hn _ _ PA.mass) p g pn
    y (fun i j=>Lτ _ _ (yl i j)) (v Gd) gn (Lτ _ _ dw) (fun a=>Lτ _ _ (dl a))
    N' ni DA pN (fun i j=>DY j i) DG PA.limW PA.limV gw pv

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
