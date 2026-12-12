import AWGNExteriorCompactTrace
import AWGNPreparedGuardSponsorRay

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

/-- A probe set records an exclusion certificate against every future compact
    trace of a disjoint block on a further common subsequence. -/
def ExteriorProbeHistory {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R}
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (W0 : Fin n→Fin d→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (τ : Nat→Nat) (A : Fin a→CentroidBlock m) (E : Fin h→Fin d→R) : Prop :=
  ∀ {b c : Nat} (δ : Nat→Nat), StrictSteps δ →
    ∀ {B : Fin b→CentroidBlock m} {F : Fin c→Fin d→R} {α : Nat→Fin b→R} {u : R} {x : Fin d→R},
      (∀ i j,A i≠B j) → ExteriorCompactTrace fr B F W0 ω v (fun t=>τ (δ t)) α u x →
      ∀ i,dot (E i) x=0

theorem ExteriorProbeHistory.ofPositiveCore {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    {τ : Nat→Nat} (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i)) (az : ∀ i,ω (A i)=0)
    (l : Fin a→R) (lp : ∀ i,0<l i) (lz : coordinates (fun i=>v (A i)) l=(fun _=>0))
    (pick : Fin h→Fin a) :
    ExteriorProbeHistory fr W0 ω v τ A (fun i=>v (A (pick i))) := by
  intro b c δ ds B F α u x sep X i
  exact X.orthogonalPositiveCore A ag az sep l lp lz (pick i)

theorem ExteriorProbeHistory.along {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    {τ : Nat→Nat} {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    (p : ExteriorProbeHistory fr W0 ω v τ A E) (ρ : Nat→Nat) (rs : StrictSteps ρ) :
    ExteriorProbeHistory fr W0 ω v (fun t=>τ (ρ t)) A E := by
  intro b c δ ds B F α u x sep X i
  exact p (fun t=>ρ (δ t)) (strict_steps_compose_sequences ρ δ rs ds) sep X i

theorem ExteriorProbeHistory.appendSponsored {m n d a h k : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    {τ : Nat→Nat} {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    (p : ExteriorProbeHistory fr W0 ω v τ A E)
    (D : Fin k→CentroidBlock m) (dg : ∀ i,good (D i)) (dz : ∀ i,ω (D i)=0)
    (sponsor : ∀ i,HistoricalGuardSponsor (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S (v (D i)))
    (atoms : ∀ i (j : Fin (sponsor i).arity),∃ l,(sponsor i).atoms j=A l)
    (sp : ∀ t,0<s t) :
    ExteriorProbeHistory fr W0 ω v τ (Fin.addCases A D) (joinVectors E (fun j=>v (D j))) := by
  intro b c δ ds B F α u x sep X i
  have asep j k : A j≠B k := by simpa only [Fin.addCases_left] using sep (Fin.castAdd _ j) k
  have dsep j k : D j≠B k := by simpa only [Fin.addCases_right] using sep (Fin.natAdd _ j) k
  have dclose j : dot (v (D j)) x=0 := by
    refine X.noReturnFromSponsor sp _ ((sponsor j).along δ ds) ?_ (X.polar _ (dg j) (dsep j) (dz j))
    intro k l
    obtain ⟨a,eq⟩ := atoms j k
    change (sponsor j).atoms k≠B l
    rw [eq]
    exact asep a l
  exact Fin.addCases (motive:=fun i=>dot (joinVectors E (fun j=>v (D j)) i) x=0)
    (fun j=>by simpa only [joinVectors,Fin.addCases_left] using p δ ds asep X j)
    (fun j=>by simpa only [joinVectors,Fin.addCases_right] using dclose j) i

theorem ExteriorProbeHistory.appendSponsoredAggregate {m n d a h k : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    {τ : Nat→Nat} {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    (p : ExteriorProbeHistory fr W0 ω v τ A E)
    (D : Fin k→CentroidBlock m) (dg : ∀ i,good (D i)) (dz : ∀ i,ω (D i)=0)
    (γ : Fin k→R) (γp : ∀ i,0<γ i)
    (sponsor : HistoricalGuardSponsor (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S
      (coordinates (fun i=>v (D i)) γ))
    (atoms : ∀ j,∃ l,sponsor.atoms j=A l)
    (sp : ∀ t,0<s t) :
    ExteriorProbeHistory fr W0 ω v τ (Fin.addCases A D) (joinVectors E (fun j=>v (D j))) := by
  intro b c δ ds B F α u x sep X i
  have asep j k : A j≠B k := by simpa only [Fin.addCases_left] using sep (Fin.castAdd _ j) k
  have dsep j k : D j≠B k := by simpa only [Fin.addCases_right] using sep (Fin.natAdd _ j) k
  let R0 := fun i=>v (D i)
  let A0 := coordinates R0 γ
  have vp i : dot (R0 i) x≤0 := X.polar _ (dg i) (dsep i) (dz i)
  have ap : dot A0 x≤0 := by
    rw [AwgnFieldProjection.dot_comm A0,show A0=coordinates R0 γ from rfl,AwgnFieldProjection.dot_coordinates]
    exact AwgnFieldProjection.finSum_nonpos _ (fun i=>by
      simpa only [AwgnFieldToolkit.mul_zero] using AwgnFieldToolkit.mul_le_mul_of_nonneg_left
        (show dot x (R0 i)≤0 from (AwgnFieldProjection.dot_comm (R0 i) x) ▸ vp i) (le_of_lt (γp i)))
  have az : dot A0 x=0 := by
    refine X.noReturnFromSponsor sp _ (sponsor.along δ ds) ?_ ap
    intro k l
    obtain ⟨a,eq⟩ := atoms k
    change sponsor.atoms k≠B l
    rw [eq]
    exact asep a l
  have dclose i : dot (v (D i)) x=0 := by
    apply polar_guard_blocks_every_positive_coordinate R0 γ x (fun j=> -A0 j)
      (fun j=>le_of_lt (γp j)) rfl vp ?_ i (γp i)
    rw [AwgnFieldProjection.dot_comm x,show (fun j=> -A0 j)=(fun j=>(-1:R)*A0 j) from funext (fun j=>by grind only),
      dot_scale_left_real,az,AwgnFieldToolkit.mul_zero]
    grind only
  exact Fin.addCases (motive:=fun i=>dot (joinVectors E (fun j=>v (D j)) i) x=0)
    (fun j=>by simpa only [joinVectors,Fin.addCases_left] using p δ ds asep X j)
    (fun j=>by simpa only [joinVectors,Fin.addCases_right] using dclose j) i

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
