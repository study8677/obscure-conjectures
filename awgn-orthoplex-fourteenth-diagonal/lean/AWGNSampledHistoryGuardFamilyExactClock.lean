import AWGNSampledHistorySponsorExactClock
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 13000000 in
theorem HistoricalCompactOn.absorbedGuardFamilyCrossOnExactClock {m n d a b e h r : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {U : Fin b→CentroidBlock m}
    {E : Fin e→Fin d→R} {F : Fin h→Fin d→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {L' : ActivatedSimplexGuards W Z o good s K H Q S G fr U F}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    {σ δ : Nat→Nat}
    (Y : HistoricalCompactOn L' W0 ω v δ) (X : HistoricalCompactOn L W0 ω v σ)
    (sp : ∀ t,0<s t) (ag : ∀ j,good (A j)) (dis : ∀ a b,A a≠U b)
    (χ : Nat→Nat) (hs : StrictSteps χ) (clk : ∀ t,L.σ (σ (χ t))=L'.σ (δ t))
    (D : Fin r→CentroidBlock m) (dg : ∀ j,good (D j)) (dz : ∀ j,ω (D j)=0)
    (sep : ∀ i j,D i≠U j) (c : Fin r→R) (cp : ∀ j,0<c j)
    (xz : X.weight=0) (eq : X.val=(fun j=> -(coordinates (fun i=>v (D i)) c j))) :
    ∀ j,dot (v (D j)) Y.val=0 := by
  let V := fun i=>v (D i)
  let R' := Fin.cases (motive:=fun _ : Fin (r+1)=>Fin d→R) X.val V
  let w : Fin (r+1)→R := Fin.cases 1 c
  let J := coordinates V c
  have cancel : X.val=(fun i=> -((1:R)*J i)) := by simpa only [J,Lean.Grind.Semiring.one_mul] using eq
  have raw i : dot (V i) Y.val≤0 := Y.polar _ (dg i) (sep i) (dz i)
  have pol : dot J Y.val≤0 := by
    have h : dot Y.val J≤0 := by
      change dot Y.val (coordinates V c)≤0
      rw [AwgnFieldProjection.dot_coordinates]
      apply AwgnFieldProjection.finSum_nonpos
      intro i
      rw [AwgnFieldProjection.dot_comm]
      have h := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (raw i) (AwgnFieldToolkit.le_of_lt (cp i))
      rwa [AwgnFieldToolkit.mul_zero] at h
    rwa [AwgnFieldProjection.dot_comm] at h
  have e := Y.noReturnFromHistoryOnExactClock X sp ag dis χ hs clk J 1 (by grind only) xz cancel pol
  have scale : X.val=(fun j=> (-(1:R))*J j) := by funext j;rw [congrFun cancel j];grind only
  have hx : dot X.val Y.val≤0 := by rw [scale,dot_scale_left_real,e];grind only
  have wpos j : 0<w j := Fin.cases (motive:=fun j=>0<w j) (by change (0:R)<1;grind only) cp j
  have dep : coordinates R' w=(fun _=>0) := by
    funext a
    simp only [coordinates,AwgnFieldProjection.finSum_succ,R',w,Fin.cases_zero,Fin.cases_succ,Lean.Grind.Semiring.one_mul]
    have e := congrFun eq a
    change X.val a= -(finSum (fun i=>c i*V i a)) at e
    grind only
  have pol' j : dot (R' j) Y.val≤0 := Fin.cases (motive:=fun j=>dot (R' j) Y.val≤0) hx raw j
  exact fun j=>positive_dependency_polar_is_orthogonal R' w wpos dep Y.val pol' j.succ

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
