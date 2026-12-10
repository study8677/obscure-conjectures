import AWGNCentroidDeviation

namespace AwgnCompletion
open AwgnFieldProjection (matVec finSum finSum_le coordinates dot codeGram)
local notation "R" => RatCompletion

theorem finite_sum_abs_cap {n : Nat} (f : Fin n→R) (C : R)
    (h : ∀ i,-C≤f i ∧ f i≤C) :
    -((n:R)*C)≤finSum f ∧ finSum f≤(n:R)*C := by
  constructor
  · have E : -((n:R)*C)=finSum (fun (_ : Fin n)=> -C) := by
      rw [finSum_const_real]
      grind
    rw [E]
    exact finSum_le _ _ (fun i=>(h i).1)
  · rw [←finSum_const_real]
    exact finSum_le _ _ (fun i=>(h i).2)

theorem projection_coordinates_box {m d : Nat}
    (V : Fin m→Fin d→R) (A : Fin m→Fin m→R) (x : Fin d→R) (B C L : R)
    (hA : ∀ i j,-B≤A i j ∧ A i j≤B)
    (hV : ∀ i j,-L≤V i j ∧ V i j≤L)
    (hp : ∀ i,-C≤dot (V i) x ∧ dot (V i) x≤C) :
    ∀ j, -((m:R)*(((m:R)*(B*C))*L))≤
      coordinates V (matVec A (fun i=>dot (V i) x)) j ∧
    coordinates V (matVec A (fun i=>dot (V i) x)) j≤(m:R)*(((m:R)*(B*C))*L) := by
  have hc i : -((m:R)*(B*C))≤matVec A (fun i=>dot (V i) x) i ∧
    matVec A (fun i=>dot (V i) x) i≤(m:R)*(B*C) :=
    finite_sum_abs_cap _ _ (fun k=>real_mul_cap _ _ _ _ (hA i k) (hp k))
  intro j
  exact finite_sum_abs_cap _ _ (fun i=>real_mul_cap _ _ _ _ (hc i) (hV i j))

theorem absorb_moving_projection_coordinate_error
    (P L A η : R) (hP : 0≤P) (hη : 0≤η) (he : η≤1/2)
    (h : P≤A+η*(L+P)) : P≤2*A+2*η*L :=
  absorb_half P (L+P) A L η hP hη he AwgnFieldToolkit.le_refl h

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
