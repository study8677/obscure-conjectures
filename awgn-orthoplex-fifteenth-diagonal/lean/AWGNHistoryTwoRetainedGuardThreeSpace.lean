import AWGNPreparedTripleGuardThreeSpace
import AWGNFourteenthAllGuardsThreeEntryDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 16000000 in
theorem history_two_retained_guard_three_space {m n a b c e f : Nat} {base : List (CentroidBlock m)}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (σ : Nat→Nat) (ss : StrictSteps σ) (PA : HistoricalCompactOn L W0 ω v σ)
    {B : Fin (b+1)→CentroidBlock m} (P : SimplexCompactCovering W W0 Z o (fun D=>D∈base) B s K S v id)
    {D : Fin (c+1)→CentroidBlock m} (J : SimplexCompactCovering W W0 Z o (fun D=>D∈base) D s K S v id)
    (ag : ∀ i,A i∈base) (bg : ∀ i,B i∈base) (dg : ∀ i,D i∈base)
    (ab : ∀ i j,A i≠B j) (ad : ∀ i j,A i≠D j) (bd : ∀ i j,B i≠D j) (sp : ∀ t,0<s t)
    (Gd : CentroidBlock m) (gg : Gd∈base)
    (ga : ∀ i,Gd≠A i) (gb : ∀ i,Gd≠B i) (gd : ∀ i,Gd≠D i)
    (gz : ω Gd=0) (gn : ∃ j,v Gd j≠0)
    (iw : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t Gd) 0) (ω Gd))
    (iv : ∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t Gd) 0*Z t Gd j) (v Gd j))
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fd : ∀ i j,F i≠D j) (gf : ∀ i,Gd≠F i)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (N : Fin (n+4)→Fin (n+7)→R) (Ni : CoordinateIndependent N)
    (ha : ∀ j,dot (N j) PA.val=0) (hp : ∀ j,dot (N j) P.val=0)
    (hd : ∀ j,dot (N j) J.val=0) (hg : ∀ j,dot (N j) (v Gd)=0) (hy : ∀ i j,dot (N j) (y i)=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z F (f+1)) ∨
    CompactThreeSpaceCircuit (Fin.addCases
      (Fin.cases PA.val (Fin.cases P.val (fun _ : Fin 1=>J.val))) (Fin.addCases (fun _ : Fin 1=>v Gd) y))
      (Fin.addCases (Fin.cases PA.weight (Fin.cases P.weight (fun _ : Fin 1=>J.weight)))
        (Fin.addCases (fun _ : Fin 1=>(0:R)) (fun _ : Fin f=>1))) := by
  classical
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let P' := P.rebase τ ts
  let J' := J.rebase τ ts
  let PB := P'.asPrepared (fun t=>sp (τ t))
  let PD := J'.asPrepared (fun t=>sp (τ t))
  let ar : Fin 3→Nat := Fin.cases a (Fin.cases b (fun _ : Fin 1=>c))
  let AR : (i : Fin 3)→Fin (ar i+1)→CentroidBlock m :=
    Fin.cases (motive:=fun i=>Fin (ar i+1)→CentroidBlock m) A
      (Fin.cases (motive:=fun i=>Fin (ar i.succ+1)→CentroidBlock m) B (fun _=>D))
  let α : Nat→(i : Fin 3)→Fin (ar i+1)→R := fun t=>
    Fin.cases (motive:=fun i=>Fin (ar i+1)→R) (L.θ (σ t))
      (Fin.cases (motive:=fun i=>Fin (ar i.succ+1)→R) (P'.α t) (fun _=>J'.α t))
  let prep : ∀ i,PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o (fun D=>D∈base)
    (fun t=>s (τ t)) K S (AR i) (fun t=>α t i) :=
    Fin.cases (motive:=fun i=>PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o (fun D=>D∈base)
      (fun t=>s (τ t)) K S (AR i) (fun t=>α t i)) PA.block
      (Fin.cases (motive:=fun i=>PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o (fun D=>D∈base)
        (fun t=>s (τ t)) K S (AR i.succ) (fun t=>α t i.succ)) PB (fun _=>PD))
  let C : Fin 3→Fin (n+7)→R := Fin.cases PA.val (Fin.cases P.val (fun _ : Fin 1=>J.val))
  let g : Fin 3→R := Fin.cases PA.weight (Fin.cases P.weight (fun _ : Fin 1=>J.weight))
  have cases3 (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := (by decide : ∀ j : Fin 3,j=0 ∨ j=1 ∨ j=2) i
  have mem i : ∀ j, AR i j∈base := by
    rcases cases3 i with rfl|rfl|rfl
    · exact ag
    · exact bg
    · exact dg
  have sep i j (ne : i≠j) : ∀ u w,AR i u≠AR j w := by
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl
    · exact (ne rfl).elim
    · exact ab
    · exact ad
    · exact fun u w=>Ne.symm (ab w u)
    · exact (ne rfl).elim
    · exact bd
    · exact fun u w=>Ne.symm (ad w u)
    · exact fun u w=>Ne.symm (bd w u)
    · exact (ne rfl).elim
  have ap t i : ∀ j,0≤α t i j := by
    rcases cases3 i with rfl|rfl|rfl
    · exact fun j=>le_of_lt (L.tp (σ t) j)
    · exact fun j=>le_of_lt (P'.ap t j)
    · exact fun j=>le_of_lt (J'.ap t j)
  have am t i : finSum (α t i)=1 := by
    rcases cases3 i with rfl|rfl|rfl
    · exact L.tm (σ t)
    · exact P'.am t
    · exact J'.am t
  have fsep i j : ∀ u,F i≠AR j u := by
    rcases cases3 j with rfl|rfl|rfl
    · exact fa i
    · exact fb i
    · exact fd i
  have dsep j : ∀ u,Gd≠AR j u := by
    rcases cases3 j with rfl|rfl|rfl
    · exact ga
    · exact gb
    · exact gd
  have cap t i j (ig : i∈base) (jg : j∈base) (ne : i≠j) : dot (Z (τ t) i) (Z (τ t) j)≤K :=
    fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ ig jg ne
  have CN i : ∀ j,dot (N j) (C i)=0 := by
    rcases cases3 i with rfl|rfl|rfl
    · exact ha
    · exact hp
    · exact hd
  have nz i : g i=0→∃ j,C i j≠0 := by
    rcases cases3 i with rfl|rfl|rfl
    · intro h
      change PA.weight=0 at h
      change ∃ j,PA.val j≠0
      apply Classical.byContradiction
      intro no
      have eq : PA.val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>no ⟨j,e⟩))
      have mass := PA.mass
      rw [h,eq] at mass
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mass
      grind only
    · exact physical_covering_val_nonzero_of_weight_zero P
    · exact physical_covering_val_nonzero_of_weight_zero J
  apply prepared_triple_guard_three_space ar W Z o (fun D=>D∈base) s K S τ ts (fun t=>sp (τ t))
    AR mem sep α ap am prep Gd gg dsep F fg fi fsep gf cap C g nz (v Gd) gn
    (limit_along_strict_steps _ _ (gz ▸ iw) τ ts) (fun j=>limit_along_strict_steps _ _ (iv j) τ ts) y
    (fun i j=>limit_along_strict_steps _ _ (yl i j) τ ts) N Ni CN hg hy
  · intro i
    rcases cases3 i with rfl|rfl|rfl
    · exact PA.limW
    · exact P'.weightL
    · exact J'.weightL
  · intro i j
    rcases cases3 i with rfl|rfl|rfl
    · exact PA.limV j
    · exact P'.valL j
    · exact J'.valL j

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
