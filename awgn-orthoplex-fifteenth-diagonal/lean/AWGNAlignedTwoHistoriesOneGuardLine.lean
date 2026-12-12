import AWGNPreparedFamilyPrependLineWithGuard
import AWGNAlignedTwoHistoriesOneCoverLine

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 23000000 in
theorem aligned_two_histories_one_guard_line {m n a b e h f : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    {B : Fin (b+1)→CentroidBlock m} {G' : Fin h→Fin (n+7)→R}
    (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B G')
    (time : ∀ t,R0.σ t=L.σ t)
    (σ : Nat→Nat) (ss : StrictSteps σ) (PA : HistoricalCompactOn L W0 ω v σ)
    (PB : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (D : CentroidBlock m) (dg : D∈base)
    (ag : ∀ i,A i∈base) (bg : ∀ i,B i∈base)
    (ab : ∀ i j,A i≠B j) (da : ∀ i,D≠A i) (db : ∀ i,D≠B i) (sp : ∀ t,0<s t)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (df : ∀ i,D≠F i)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (N : Fin (n+6)→Fin (n+7)→R) (Ni : CoordinateIndependent N)
    (ha : ∀ j,dot (N j) PA.val=0) (hp : ∀ j,dot (N j) PB.val=0)
    (hd : ∀ j,dot (N j) (v D)=0) (hy : ∀ i j,dot (N j) (y i)=0)
    (dw : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) 0)
    (dl : ∀ i,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D i) (v D i))
    (dn : ∃ j,v D j≠0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z F (2+f)) ∨
    let C : Fin 2→Fin (n+7)→R := Fin.cases PA.val (fun _ : Fin 1=>PB.val)
    let g : Fin 2→R := Fin.cases PA.weight (fun _ : Fin 1=>PB.weight)
    ∃ i : Fin 2,g i=0 ∧ ∃ r : R,0<r ∧ (∀ a,C i a+r*v D a=0) ∧
      (∀ j,j≠i→dot (v D) (C j)=0 ∧ 0<g j ∧ C j=(fun _=>0)) ∧
      (∀ j,dot (v D) (y j)=0 ∧ y j=(fun _=>0)) := by
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let R' := R0.withExactScheduleSix L.σ time
  let F' : Fin (f+1)→CentroidBlock m := Fin.cases D F
  have mg i : F' i∈base := Fin.cases (motive:=fun i=>F' i∈base) dg fg i
  have mi : Function.Injective F' := by
    intro i j
    revert j
    refine Fin.cases (motive:=fun i=>∀ j,F' i=F' j→i=j) ?_ ?_ i
    · intro j
      exact Fin.cases (motive:=fun j=>F' 0=F' j→0=j) (fun _=>rfl)
        (fun j eq=>False.elim (df j eq)) j
    · intro i j
      exact Fin.cases (motive:=fun j=>F' i.succ=F' j→i.succ=j)
        (fun eq=>False.elim (df i eq.symm)) (fun j eq=>congrArg Fin.succ (fi eq)) j
  have cap t i j (ne : i≠j) : dot (Z (τ t) (F' i)) (Z (τ t) (F' j))≤K :=
    fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (mg i) (mg j) (fun h=>ne (mi h))
  have nz (g : R) (x : Fin (n+7)→R) (mass : g+coordSize x=1) (gz : g=0) : ∃ j,x j≠0 := by
    apply Classical.byContradiction
    intro no
    have eq : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>no ⟨j,e⟩))
    rw [gz,eq] at mass
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mass
    grind only
  exact prepared_family_prepend_line_with_guard (fun _ : Fin 1=>b) W Z o (fun D=>D∈base) s K S τ ts (fun t=>sp (τ t))
    A ag (fun _=>B) (fun _=>bg) (fun _=>ab) (fun i j ne=>False.elim (ne (Subsingleton.elim i j)))
    (fun t=>L.θ (σ t)) (fun t _=>R'.θ (σ t)) (fun t i=>le_of_lt (L.tp _ i)) (fun t=>L.tm _)
    (fun t _ i=>le_of_lt (R'.tp _ i)) (fun t _=>R'.tm _) PA.block (fun _=>PB.block)
    F fg fa (fun a _=>fb a) D dg da (fun _=>db) df cap PA.val PA.weight (nz _ _ PA.mass)
    (fun _=>PB.val) (fun _=>PB.weight) (fun _=>nz _ _ PB.mass)
    y (fun i j=>limit_along_strict_steps _ _ (yl i j) τ ts)
    (v D) dn (limit_along_strict_steps _ _ dw τ ts) (fun i=>limit_along_strict_steps _ _ (dl i) τ ts)
    N Ni ha (fun _=>hp) hy hd PA.limW PA.limV (fun _=>PB.limW) (fun _=>PB.limV)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
