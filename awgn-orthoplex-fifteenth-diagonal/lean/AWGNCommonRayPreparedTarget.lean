import AWGNTenthOneFreeTerminalPreparation
import AWGNTwoPositiveWidthEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def ZeroMergedBlockCrossPacket.asPrepared {m n d a : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K S : R} {A : Fin a→CentroidBlock m} {γ : Nat→Fin a→R}
    (P : ZeroMergedBlockCrossPacket W Z o good s K S A γ) :
    PreparedBlockCrossBudget W Z o good s K S A γ :=
  ⟨P.r,P.p,P.loc,P.po,P.hp,P.loss,P.axis,P.coeff,P.loss0,P.axis0,P.coeff0,
    P.lossL,P.axisL,P.coeffL,P.ext,P.ax,P.budget⟩

set_option maxHeartbeats 10000000 in
theorem two_prepared_common_ray_targets {m n d a b f : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R) (K S : R)
    (sp : ∀ t,0<s t)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (ba : ∀ i j,B i≠A j) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (α : Nat→Fin a→R) (β : Nat→Fin b→R) (bp : ∀ t i,0≤β t i) (bm : ∀ t,finSum (β t)=1)
    (P : PreparedBlockCrossBudget W Z o good s K S A α)
    (Q : PreparedBlockCrossBudget W Z o good s K S B β)
    (g : Fin d→R) (g0 : 0≤dot g g) (x y : Fin d→R) (z : Fin f→Fin d→R)
    (xr : ∃ c:R,0≤c ∧ ∀ j,x j= -(c*g j))
    (yr : ∃ c:R,0≤c ∧ ∀ j,y j= -(c*g j))
    (zr : ∀ i,∃ c:R,0≤c ∧ ∀ j,z i j= -(c*g j)) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let V := fun t=>coordinates (fun i=>Z t (B i)) (β t)
    let VP := fun t=>orthogonalResidual (fun i=>W t (P.p i)) (P.hp t) (U t)
    let VQ := fun t=>orthogonalResidual (fun i=>W t (Q.p i)) (Q.hp t) (V t)
    (∀ j,RealConverges (fun t=>VP t j) (x j)) →
    (∀ j,RealConverges (fun t=>VQ t j) (y j)) →
    (∀ i j,RealConverges (fun t=>Z t (F i) j) (z i j)) →
    HasTargetDotEdges (2+f) (fun t=>Fin.addCases (m:=2) (Fin.cases (U t) (fun _ : Fin 1=>V t)) (fun i=>Z t (F i))) := by
  intro U V VP VQ xl yl zl
  let N : Fin (2+f)→Fin d→R := Fin.addCases (m:=2) (Fin.cases x (fun _ : Fin 1=>y)) z
  have common i : ∃ c:R,0≤c ∧ ∀ j,N i j= -(c*g j) :=
    Fin.addCases (motive:=fun i=>∃ c:R,0≤c ∧ ∀ j,N i j= -(c*g j))
      (fun i=>by
        change ∃ c:R,0≤c ∧ ∀ j,N (Fin.castAdd f i) j= -(c*g j)
        simp only [N,Fin.addCases_left]
        exact Fin.cases (motive:=fun i=>∃ c:R,0≤c ∧ ∀ j,Fin.cases x (fun _ : Fin 1=>y) i j= -(c*g j)) xr (fun _=>yr) i)
      (fun i=>by simpa only [N,Fin.addCases_right] using zr i) i
  apply two_prepared_bounded_cross_target W Z o good s K S sp A B F bg fg ba fa fb α β bp bm P Q x y z xl yl zl
  intro i j _
  rcases common i with ⟨ci,pi,ei⟩
  rcases common j with ⟨cj,pj,ej⟩
  exact negative_common_ray_dot_nonnegative g (N i) (N j) ci cj pi pj g0 ei ej

theorem ray_divided_by_positive_scale {d : Nat} (v x : Fin d→R) (a : R) (ap : 0<a)
    (h : ∃ c:R,0≤c ∧ ∀ j,x j= -(c*v j)) :
    ∃ c:R,0≤c ∧ ∀ j,x j/a= -(c*v j) := by
  obtain ⟨c,c0,eq⟩ := h
  exact ⟨c/a,frame_div_nonnegative _ _ c0 ap,fun j=>by rw [eq];grind only⟩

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
