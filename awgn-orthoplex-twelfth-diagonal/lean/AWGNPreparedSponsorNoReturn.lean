import AWGNHistoricalGuardSponsor
import AWGNTwoHistoryCompactAlignment

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates)
open AwgnFieldToolkit (le_of_lt)

theorem PreparedBlockCrossBudget.ownerIndicesInjective {m n d a : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R} {K S : R}
    {A : Fin a→CentroidBlock m} {α : Nat→Fin a→R}
    (p : PreparedBlockCrossBudget W Z o good s K S A α) : Function.Injective p.p :=
  fun _ _=>independent_pullback_indices_injective (W 0) p.p (p.hp 0) _ _

theorem HistoricalCompactOn.noReturnFromSponsor {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R} {σ : Nat→Nat}
    (P : HistoricalCompactOn L W0 ω v σ)
    (sp : ∀ t,0<s t) (D : Fin d→R)
    (sponsor : HistoricalGuardSponsor (fun t=>W (L.σ (σ t))) (fun t=>Z (L.σ (σ t))) o good
      (fun t=>s (L.σ (σ t))) K S D)
    (dis : ∀ i j,sponsor.atoms i≠A j) (xp : dot D P.val≤0) :
    dot D P.val=0 := by
  let τ := fun t=>L.σ (σ t)
  let U := fun t=>coordinates (fun j=>Z (τ t) (A j)) (L.θ (σ t))
  let V := fun t=>coordinates (fun j=>Z (τ t) (sponsor.atoms j)) (sponsor.coeff t)
  let p := fun t=>orthogonalResidual (fun j=>W (τ t) (P.block.p j)) (P.block.hp t) (U t)
  let q := fun t=>orthogonalResidual (fun j=>W (τ t) (sponsor.budget.p j)) (sponsor.budget.hp t) (V t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>p t) 0
  have rel : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (p t) (q t)) K :=
    two_prepared_blocks_relative_score (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t))
      (fun t=>sp (τ t)) K S A sponsor.atoms sponsor.goodAtoms dis
      (fun t=>L.θ (σ t)) sponsor.coeff sponsor.coeffNonneg sponsor.mass P.block sponsor.budget
  exact consumed_guard_no_return_from_disjoint_sponsor U V p q K w sponsor.scale
    (fun _=>le_of_lt (compact_weight_positive _ _)) sponsor.scaleNonneg P.weight P.limW sponsor.vanishes
    P.val D sponsor.radius sponsor.radiusPos xp P.limV sponsor.rayLimit rel

theorem HistoricalCompactOn.orthogonalPositiveCore {m n d a h b : Nat}
    {W : Nat→Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R} {σ : Nat→Nat}
    (P : HistoricalCompactOn L W0 ω v σ) (B : Fin b→CentroidBlock m) (bg : ∀ i,good (B i))
    (bz : ∀ i,ω (B i)=0) (sep : ∀ i j,B i≠A j)
    (lam : Fin b→R) (pos : ∀ i,0<lam i) (dep : coordinates (fun i=>v (B i)) lam=(fun _=>0)) :
    ∀ i,dot (v (B i)) P.val=0 :=
  positive_dependency_polar_is_orthogonal (fun i=>v (B i)) lam pos dep P.val
    (fun i=>P.polar (B i) (bg i) (sep i) (bz i))

theorem HistoricalCompactOn.remainingRayOfTwoHistories {m n d a h b e : Nat}
    {W : Nat→Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R} {σ : Nat→Nat}
    (P : HistoricalCompactOn L W0 ω v σ) (sp : ∀ t,0<s t)
    (B : Fin b→CentroidBlock m) (bg : ∀ i,good (B i)) (bz : ∀ i,ω (B i)=0) (bs : ∀ i j,B i≠A j)
    (β : Fin b→R) (bp : ∀ i,0<β i) (bd : coordinates (fun i=>v (B i)) β=(fun _=>0))
    (C : Fin e→CentroidBlock m) (cg : ∀ i,good (C i)) (cz : ∀ i,ω (C i)=0) (cs : ∀ i j,C i≠A j)
    (γ : Fin e→R) (cp : ∀ i,0<γ i) (cd : coordinates (fun i=>v (C i)) γ=(fun _=>0))
    (D T : CentroidBlock m) (dg : good D) (dz : ω D=0) (ds : ∀ i,D≠A i)
    (tg : good T) (tz : ω T=0) (ts : ∀ i,T≠A i)
    (spD : HistoricalGuardSponsor (fun t=>W (L.σ (σ t))) (fun t=>Z (L.σ (σ t))) o good
      (fun t=>s (L.σ (σ t))) K S (v D))
    (spSep : ∀ i j,spD.atoms i≠A j)
    (tp : 0<dot (v T) (v T)) (tW : ∀ i,dot (W0 i) (v T)=0) (tE : ∀ i,dot (E i) (v T)=0)
    (tB : ∀ i,dot (v (B i)) (v T)=0) (tC : ∀ i,dot (v (C i)) (v T)=0)
    (tD : dot (v D) (v T)=0)
    (span : ∀ x : Fin d→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
      (∀ i,dot (v (B i)) x=0)→(∀ i,dot (v (C i)) x=0)→dot (v D) x=0→dot (v T) x=0→x=(fun _=>0)) :
    ∃ c:R,c≤0 ∧ P.val=(fun j=>c*v T j) := by
  have zero := P.noReturnFromSponsor sp (v D) spD spSep (P.polar D dg ds dz)
  have hB := P.orthogonalPositiveCore B bg bz bs β bp bd
  have hC := P.orthogonalPositiveCore C cg cz cs γ cp cd
  let coeff := dot (v T) P.val / dot (v T) (v T)
  have cn : coeff≤0 := by
    have pn := P.polar T tg ts tz
    have pp := AwgnFieldToolkit.mul_nonneg (show 0≤ -dot (v T) P.val by grind only)
      (le_of_lt (inverse_positive_of_positive _ tp))
    dsimp [coeff];grind only
  let x := fun j=>P.val j + (-coeff)*v T j
  have form y : dot y x=dot y P.val+(-coeff)*dot y (v T) := by
    unfold x
    rw [AwgnFieldProjection.dot_add_right,dot_scale_right_real]
  have kills y (py : dot y P.val=0) (ty : dot y (v T)=0) : dot y x=0 := by
    rw [form,py,ty,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero]
  have tx : dot (v T) x=0 := by
    have e := AwgnFieldToolkit.div_mul_cancel (a:=dot (v T) P.val) (show dot (v T) (v T)≠0 by grind only)
    rw [form]
    change coeff*dot (v T) (v T)=dot (v T) P.val at e
    rw [←e];grind only
  have xx := span x (fun i=>kills _ (P.orthW i) (tW i)) (fun i=>kills _ (P.orthE i) (tE i))
    (fun i=>kills _ (hB i) (tB i)) (fun i=>kills _ (hC i) (tC i)) (kills _ zero tD) tx
  refine ⟨coeff,cn,?_⟩
  funext j
  have H := congrFun xx j
  change P.val j + (-coeff)*v T j=0 at H
  grind only

theorem finite_exterior_no_return_from_historical_sponsor {m n d : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m}
    {good : CentroidBlock m→Prop} {s : Nat→R} {K S : R} {D : Fin d→R}
    (S' : HistoricalGuardSponsor W Z o good s K S D)
    (F : CentroidBlock m) (fg : good F) (dis : ∀ i,F≠S'.atoms i)
    (y : Fin d→R) (yL : ∀ j,RealConverges (fun t=>Z t F j) (y j)) (yp : dot D y≤0) :
    dot D y=0 := by
  let U := fun t=>coordinates (fun j=>Z t (S'.atoms j)) (S'.coeff t)
  let Q := fun t=>orthogonalResidual (fun j=>W t (S'.budget.p j)) (S'.budget.hp t) (U t)
  have a := S'.budget.external_relative F fg dis
  have rel : RelativeScoreTail (fun t=>dot (Z t F) (U t)) (fun t=>dot (Z t F) (Q t)) K := by
    rw [show (fun t=>dot (Z t F) (U t)) = (fun t=>dot (U t) (Z t F)) by funext t;exact dot_comm _ _,
      show (fun t=>dot (Z t F) (Q t)) = (fun t=>dot (Q t) (Z t F)) by funext t;exact dot_comm _ _]
    exact a
  exact consumed_guard_no_return_from_disjoint_sponsor (fun t=>Z t F) U (fun t=>Z t F) Q K (fun _=>1) S'.scale
    (fun _=>by grind only) S'.scaleNonneg 1 (limit_const 1) S'.vanishes y D S'.radius S'.radiusPos yp
    (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using yL j) S'.rayLimit rel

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
