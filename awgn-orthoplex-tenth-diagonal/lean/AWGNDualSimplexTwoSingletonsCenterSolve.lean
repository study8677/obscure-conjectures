import AWGNCenteredSimplexCalibration

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

/-- Solve both simplex tangent corrections and their relative mass at once.
The first three rows are the second macro and both singleton limits.
The remaining rows are independently chosen heavy direction columns. -/
theorem dual_simplex_two_singletons_center_solve {a b d : Nat}
    (A : Nat→Fin (a+1)→Fin d→R) (B : Nat→Fin (b+1)→Fin d→R)
    (α IA : Nat→Fin (a+1)→R) (β IB : Nat→Fin (b+1)→R)
    (w u : Nat→R) (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (vA : Fin (a+1)→Fin d→R) (vB : Fin (b+1)→Fin d→R)
    (Y Z : Nat→Fin d→R) (y z : Nat→R) (xA xB xY xZ : Fin d→R) (r₀ h₀ s₀ : R)
    (YL : ∀ j,RealConverges (fun t=>y t*Y t j) (xY j))
    (ZL : ∀ j,RealConverges (fun t=>z t*Z t j) (xZ j))
    (opp : ∀ j,xA j + r₀*xB j+h₀*xY j+s₀*xZ j=0)
    (ind : CoordinateIndependent (Fin.cases xB
      (Fin.cases xY (Fin.cases xZ (Fin.addCases (fun i : Fin a=>vA i.succ) (fun i : Fin b=>vB i.succ))))))
    (NA : ∀ i,RealConverges (fun t=>IA t i/w t) 0)
    (NB : ∀ i,RealConverges (fun t=>IB t i/u t) 0)
    (LA : ∀ i j,RealConverges (fun t=>IA t i*A t i j) (vA i j))
    (LB : ∀ i j,RealConverges (fun t=>IB t i*B t i j) (vB i j))
    (MA : ∀ j,RealConverges (fun t=>w t*coordinates (A t) (α t) j) (xA j))
    (MB : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (xB j)) :
    ∃ J : Nat, ∃ r h k : Nat→R, ∃ cA : Nat→Fin (a+1)→R, ∃ cB : Nat→Fin (b+1)→R,
      RealConverges r r₀ ∧ RealConverges h h₀ ∧ RealConverges k s₀ ∧ (∀ i,RealConverges (fun t=>cA t i) 0) ∧
      (∀ i,RealConverges (fun t=>cB t i) 0) ∧
      let E : Fin ((((a+b)+1)+1)+1)→Fin d→R := Fin.cases xB
        (Fin.cases xY (Fin.cases xZ (Fin.addCases (fun i : Fin a=>vA i.succ) (fun i : Fin b=>vB i.succ))))
      let Rsum := fun t j=>w (t+J)*coordinates (A (t+J)) (α (t+J)) j +
        r t*u (t+J)*coordinates (B (t+J)) (β (t+J)) j + h t*y (t+J)*Y (t+J) j + k t*z (t+J)*Z (t+J) j +
        coordinates (simplexCenterColumns (A (t+J)) (α (t+J)) (IA (t+J))) (cA t) j +
        coordinates (simplexCenterColumns (B (t+J)) (β (t+J)) (IB (t+J))) (cB t) j
      (∀ t i,dot (E i) (Rsum t)=0) ∧ ∀ j,RealConverges (fun t=>Rsum t j) 0 := by
  let CA t := simplexCenterColumns (A t) (α t) (IA t)
  let CB t := simplexCenterColumns (B t) (β t) (IB t)
  let U t j := w t*coordinates (A t) (α t) j
  let V t j := u t*coordinates (B t) (β t) j
  let E : Fin ((((a+b)+1)+1)+1)→Fin d→R := Fin.cases xB
    (Fin.cases xY (Fin.cases xZ (Fin.addCases (fun i : Fin a=>vA i.succ) (fun i : Fin b=>vB i.succ))))
  let C : Nat→Fin ((((a+b)+1)+1)+1)→Fin d→R := fun t=>Fin.cases (V t)
    (Fin.cases (fun j=>y t*Y t j) (Fin.cases (fun j=>z t*Z t j) (Fin.addCases (fun i : Fin a=>CA t i.succ) (fun i : Fin b=>CB t i.succ))))
  let g : Fin ((((a+b)+1)+1)+1)→R := Fin.cases r₀ (Fin.cases h₀ (Fin.cases s₀ (fun _=>0)))
  have cAL := simplex_center_columns_keep_heavy_limits A α IA w vA xA wp NA LA MA
  have cBL := simplex_center_columns_keep_heavy_limits B β IB u vB xB up NB LB MB
  have CL i j : RealConverges (fun t=>C t i j) (E i j) := by
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>C t i j) (E i j)) (MB j) ?_ i
    intro i
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>C t i.succ j) (E i.succ j)) (YL j) ?_ i
    intro i
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>C t i.succ.succ j) (E i.succ.succ j)) (ZL j) ?_ i
    intro i
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>C t i.succ.succ.succ j) (E i.succ.succ.succ j)) ?_ ?_ i
    · intro k
      simpa only [C,E,Fin.cases_succ,Fin.addCases_left] using cAL k.succ j
    · intro k
      simpa only [C,E,Fin.cases_succ,Fin.addCases_right] using cBL k.succ j
  have base : coordinates E g=(fun j=> -(xA j)) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ]
    change r₀*xB j+(h₀*xY j + (s₀*xZ j+finSum (fun i : Fin (a+b)=>0*E i.succ.succ.succ j)))= -(xA j)
    rw [show (fun i : Fin (a+b)=>0*E i.succ.succ.succ j)=(fun _=>0) by funext i; grind only,
      AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
    have H:=opp j
    grind only
  obtain ⟨J,u,uL,u0,UL⟩ := moving_independent_probe_cancel C E U xA g ind CL MA base
  let r := fun t=>u t 0
  let h := fun t=>u t ((0 : Fin (((a+b)+1)+1)).succ)
  let k := fun t=>u t ((0 : Fin ((a+b)+1)).succ.succ)
  let cA : Nat→Fin (a+1)→R := fun t=>Fin.cases 0 (fun i=>u t (Fin.castAdd b i).succ.succ.succ)
  let cB : Nat→Fin (b+1)→R := fun t=>Fin.cases 0 (fun i=>u t (Fin.natAdd a i).succ.succ.succ)
  have la i : RealConverges (fun t=>cA t i) 0 := by
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>cA t i) 0) (limit_const 0) ?_ i
    intro k
    exact uL (Fin.castAdd b k).succ.succ.succ
  have lb i : RealConverges (fun t=>cB t i) 0 := by
    refine Fin.cases (motive:=fun i=>RealConverges (fun t=>cB t i) 0) (limit_const 0) ?_ i
    intro k
    exact uL (Fin.natAdd a k).succ.succ.succ
  refine ⟨J,r,h,k,cA,cB,uL 0,uL ((0 : Fin (((a+b)+1)+1)).succ),uL ((0 : Fin ((a+b)+1)).succ.succ),la,lb,?_⟩
  intro _ Rsum
  have Eq t : Rsum t=(fun j=>U (t+J) j+coordinates (C (t+J)) (u t) j) := by
    funext j
    simp only [Rsum,U,coordinates,CA,CB,C,AwgnFieldProjection.finSum_succ,
      Fin.cases_zero,Fin.cases_succ,AwgnFieldProjection.finSum_partition,
      Fin.addCases_left,Fin.addCases_right,cA,cB,r,h,k,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add,V]
    grind only
  exact ⟨fun t i=>by rw [Eq];exact u0 t i,fun j=>by simpa only [Eq] using UL j⟩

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
