import AWGNProjectionError

namespace AwgnCompletion
open AwgnFieldProjection (finSum finSum_scale finSum_le matVec matVec_sub basisVec)
local notation "R" => RatCompletion

theorem inverse_difference_entry {n : Nat} (A D : Fin n→Fin n→R)
    (hA : TrivialKernel A) (hD : TrivialKernel D) (i j : Fin n) :
    matrixInverse A hA i j-matrixInverse D hD i j =
      finSum (fun k=>matrixInverse A hA i k *
        finSum (fun l=>(D k l-A k l)*matrixInverse D hD l j)) := by
  let a := linearSolve A hA (basisVec j)
  let d := linearSolve D hD (basisVec j)
  let v : Fin n→R := fun i=>a i-d i
  have E := congrFun (matrix_inverse_left A hA v) i
  change v i=_
  rw [←E,matVec_sub,show matVec A a=basisVec j from linearSolve_spec A hA _,
    ←(show matVec D d=basisVec j from linearSolve_spec D hD _)]
  unfold matVec
  congr
  funext k
  congr 1
  dsimp only
  rw [←AwgnFieldProjection.finSum_sub]
  congr
  funext l
  dsimp [d,matrixInverse]
  grind

theorem finSum_const_real (n : Nat) (c : R) :
    finSum (n:=n) (fun _=>c) = (n:R)*c := by
  induction n with
  | zero =>
    rw [AwgnFieldProjection.finSum_zero_size]
    change 0=(0:R)*c
    grind
  | succ n ih =>
    rw [AwgnFieldProjection.finSum_succ,ih]
    have h : ((n+1:Nat):R)=(n:R)+1 := by
      change ofRat ((n+1:Nat):Rat)=ofRat (n:Rat)+ofRat 1
      rw [←ofRat_add]
      congr 1
      push_cast
      rfl
    rw [h]
    grind

theorem inverse_difference_scaled_bound {n : Nat} (A D : Fin n→Fin n→R)
    (hA : TrivialKernel A) (hD : TrivialKernel D) (t B C : R)
    (hAB : ∀ i j, -B≤matrixInverse A hA i j ∧ matrixInverse A hA i j≤B)
    (hDB : ∀ i j, -B≤matrixInverse D hD i j ∧ matrixInverse D hD i j≤B)
    (hAD : ∀ i j, -C≤t*(D i j-A i j) ∧ t*(D i j-A i j)≤C)
    (i j : Fin n) :
    -((n:R)*((n:R)*(B*C*B)))≤t*(matrixInverse A hA i j-matrixInverse D hD i j) ∧
      t*(matrixInverse A hA i j-matrixInverse D hD i j)≤(n:R)*((n:R)*(B*C*B)) := by
  have hscale : t*(matrixInverse A hA i j-matrixInverse D hD i j) =
      finSum (fun k=>finSum (fun l=>matrixInverse A hA i k *
        (t*(D k l-A k l))*matrixInverse D hD l j)) := by
    rw [inverse_difference_entry,←finSum_scale]
    congr
    funext k
    rw [show t * (matrixInverse A hA i k * (finSum (fun l => (D k l-A k l)*matrixInverse D hD l j))) = (t * matrixInverse A hA i k) * finSum (fun l => (D k l-A k l)*matrixInverse D hD l j) by grind, ←finSum_scale]
    congr
    funext l
    grind
  have hterm k l := real_mul_cap _ _ (B*C) B
     (real_mul_cap _ _ B C (hAB i k) (hAD k l)) (hDB l j)
  rw [hscale]
  constructor
  · calc
      _ = finSum (fun _ : Fin n => finSum (fun _ : Fin n => -(B*C*B))) := by
        simp only [finSum_const_real]
        grind
      _ ≤ _ := finSum_le _ _ (fun k=>finSum_le _ _ (fun l=>(hterm k l).1))
  · calc
      _ ≤ finSum (fun _ : Fin n => finSum (fun _ : Fin n => (B*C*B))) :=
        finSum_le _ _ (fun k=>finSum_le _ _ (fun l=>(hterm k l).2))
      _ = _ := by simp only [finSum_const_real]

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
