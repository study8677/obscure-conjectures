import AWGNCenteredSimplexCalibration

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent joinVectors)

set_option maxHeartbeats 12000000 in
theorem dual_simplex_guard_family_center_solve {a b g d : Nat}
    (A : Nat→Fin (a+1)→Fin d→R) (B : Nat→Fin (b+1)→Fin d→R)
    (α IA : Nat→Fin (a+1)→R) (β IB : Nat→Fin (b+1)→R)
    (w u : Nat→R) (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (vA : Fin (a+1)→Fin d→R) (vB : Fin (b+1)→Fin d→R)
    (Y : Nat→Fin g→Fin d→R) (vY : Fin g→Fin d→R) (y : Nat→Fin g→R)
    (xA xB : Fin d→R) (r₀ : R) (c₀ : Fin g→R)
    (YL : ∀ i j,RealConverges (fun t=>y t i*Y t i j) (vY i j))
    (opp : ∀ j,xA j + r₀*xB j+coordinates vY c₀ j=0)
    (ind : CoordinateIndependent (Fin.cases xB (joinVectors vY
      (joinVectors (fun i : Fin a=>vA i.succ) (fun i : Fin b=>vB i.succ)))))
    (NA : ∀ i,RealConverges (fun t=>IA t i/w t) 0)
    (NB : ∀ i,RealConverges (fun t=>IB t i/u t) 0)
    (LA : ∀ i j,RealConverges (fun t=>IA t i*A t i j) (vA i j))
    (LB : ∀ i j,RealConverges (fun t=>IB t i*B t i j) (vB i j))
    (MA : ∀ j,RealConverges (fun t=>w t*coordinates (A t) (α t) j) (xA j))
    (MB : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (xB j)) :
    ∃ J : Nat,∃ r : Nat→R,∃ c : Nat→Fin g→R,∃ cA : Nat→Fin (a+1)→R,∃ cB : Nat→Fin (b+1)→R,
      RealConverges r r₀ ∧ (∀ i,RealConverges (fun t=>c t i) (c₀ i)) ∧
      (∀ i,RealConverges (fun t=>cA t i) 0) ∧ (∀ i,RealConverges (fun t=>cB t i) 0) ∧
      let E : Fin ((g+(a+b))+1)→Fin d→R := Fin.cases xB (joinVectors vY
        (joinVectors (fun i : Fin a=>vA i.succ) (fun i : Fin b=>vB i.succ)))
      let Rsum := fun t j=>w (t+J)*coordinates (A (t+J)) (α (t+J)) j +
        r t*u (t+J)*coordinates (B (t+J)) (β (t+J)) j +
        coordinates (fun i k=>y (t+J) i*Y (t+J) i k) (c t) j +
        coordinates (simplexCenterColumns (A (t+J)) (α (t+J)) (IA (t+J))) (cA t) j +
        coordinates (simplexCenterColumns (B (t+J)) (β (t+J)) (IB (t+J))) (cB t) j
      (∀ t i,dot (E i) (Rsum t)=0) ∧ ∀ j,RealConverges (fun t=>Rsum t j) 0 := by
  let CA t := simplexCenterColumns (A t) (α t) (IA t)
  let CB t := simplexCenterColumns (B t) (β t) (IB t)
  let U t j := w t*coordinates (A t) (α t) j
  let V t j := u t*coordinates (B t) (β t) j
  let E : Fin ((g+(a+b))+1)→Fin d→R := Fin.cases xB (joinVectors vY
    (joinVectors (fun i : Fin a=>vA i.succ) (fun i : Fin b=>vB i.succ)))
  let YC := fun t i j=>y t i*Y t i j
  let C : Nat→Fin ((g+(a+b))+1)→Fin d→R := fun t=>Fin.cases (V t)
    (joinVectors (YC t) (joinVectors (fun i : Fin a=>CA t i.succ) (fun i : Fin b=>CB t i.succ)))
  let z : Fin ((g+(a+b))+1)→R := Fin.cases r₀ (Fin.addCases c₀ (fun _ : Fin (a+b)=>0))
  have cAL := simplex_center_columns_keep_heavy_limits A α IA w vA xA wp NA LA MA
  have cBL := simplex_center_columns_keep_heavy_limits B β IB u vB xB up NB LB MB
  have CL i j : RealConverges (fun t=>C t i j) (E i j) := by
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>C t i j) (E i j)) (MB j) ?_ i
    intro i
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>C t i.succ j) (E i.succ j)) ?_ ?_ i
    · intro k
      simpa only [C,E,Fin.cases_succ,joinVectors,Fin.addCases_left,YC] using YL k j
    · intro k
      refine Fin.addCases (motive:=fun k=>RealConverges (fun t=>C t (Fin.natAdd g k).succ j) (E (Fin.natAdd g k).succ j)) ?_ ?_ k
      · intro k
        simpa only [C,E,Fin.cases_succ,joinVectors,Fin.addCases_right,Fin.addCases_left] using cAL k.succ j
      · intro k
        simpa only [C,E,Fin.cases_succ,joinVectors,Fin.addCases_right] using cBL k.succ j
  have base : coordinates E z=(fun j=> -(xA j)) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_partition (m:=g) (k:=a+b)]
    simp only [z,E,Fin.cases_zero,Fin.cases_succ,joinVectors,Fin.addCases_left,Fin.addCases_right,
      AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
    have h := opp j
    change r₀*xB j+coordinates vY c₀ j= -(xA j)
    grind only
  obtain ⟨J,k,kL,k0,kLim⟩ := moving_independent_probe_cancel C E U xA z ind CL MA base
  let r := fun t=>k t 0
  let c := fun t i=>k t (Fin.castAdd (a+b) i).succ
  let cA : Nat→Fin (a+1)→R := fun t=>Fin.cases 0 (fun i=>k t (Fin.natAdd g (Fin.castAdd b i)).succ)
  let cB : Nat→Fin (b+1)→R := fun t=>Fin.cases 0 (fun i=>k t (Fin.natAdd g (Fin.natAdd a i)).succ)
  have lc i : RealConverges (fun t=>c t i) (c₀ i) := by
    simpa only [c,z,Fin.cases_succ,Fin.addCases_left] using kL (Fin.castAdd (a+b) i).succ
  have la i : RealConverges (fun t=>cA t i) 0 := by
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>cA t i) 0) (limit_const 0) ?_ i
    intro j
    simpa only [cA,z,Fin.cases_succ,Fin.addCases_right] using kL (Fin.natAdd g (Fin.castAdd b j)).succ
  have lb i : RealConverges (fun t=>cB t i) 0 := by
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>cB t i) 0) (limit_const 0) ?_ i
    intro j
    simpa only [cB,z,Fin.cases_succ,Fin.addCases_right] using kL (Fin.natAdd g (Fin.natAdd a j)).succ
  refine ⟨J,r,c,cA,cB,kL 0,lc,la,lb,?_⟩
  intro _ Rsum
  have eq t : Rsum t=(fun j=>U (t+J) j+coordinates (C (t+J)) (k t) j) := by
    funext j
    simp only [Rsum,U,coordinates,CA,CB,C,AwgnFieldProjection.finSum_succ,
      Fin.cases_zero,Fin.cases_succ,AwgnFieldProjection.finSum_partition,joinVectors,
      Fin.addCases_left,Fin.addCases_right,cA,cB,c,r,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add,V,YC]
    grind only
  exact ⟨fun t i=>by rw [eq];exact k0 t i,fun j=>by simpa only [eq] using kLim j⟩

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
