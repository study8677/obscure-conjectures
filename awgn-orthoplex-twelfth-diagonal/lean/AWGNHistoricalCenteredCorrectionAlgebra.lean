import AWGNHistoricalCenterCalibration

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum)
open AwgnFieldToolkit (div_mul_cancel)

set_option maxHeartbeats 5000000 in
theorem historical_centered_correction_sum_and_coordinates {a h d : Nat}
    (A : Fin a→Fin d→R) (α : Fin a→R) (D : Fin h→Fin a→R) (c : Fin h→R)
    (κ : R) (κn : κ≠0) (mass : finSum α=1) (center : ∀ i,finSum (D i)=0) :
    let ψ := fun i=>α i+finSum (fun j=>c j*D j i)/κ
    finSum ψ=1 ∧
      ∀ j,κ*coordinates A ψ j=κ*coordinates A α j+coordinates (fun i=>coordinates A (D i)) c j := by
  intro ψ
  constructor
  · have eq : ψ=(fun i=>α i+(1/κ)*finSum (fun j=>c j*D j i)) := by
      funext i
      dsimp [ψ]
      grind only
    rw [eq,AwgnFieldProjection.finSum_add,AwgnFieldProjection.finSum_scale,AwgnFieldProjection.finSum_swap,mass]
    have E j : finSum (fun i=>c j*D j i)=0 := by
      rw [AwgnFieldProjection.finSum_scale,center,AwgnFieldToolkit.mul_zero]
    simp only [E,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero]
  · intro j
    unfold coordinates
    rw [←AwgnFieldProjection.finSum_scale]
    have Eq : (fun i=>κ*(ψ i*A i j))=
        (fun i=>κ*(α i*A i j)+finSum (fun o=>c o*(D o i*A i j))) := by
      funext i
      have H := div_mul_cancel (a:=finSum (fun o=>c o*D o i)) κn
      have ee : (fun o=>c o*(D o i*A i j))=(fun o=>A i j*(c o*D o i)) := by funext o;grind only
      rw [ee,AwgnFieldProjection.finSum_scale]
      dsimp [ψ]
      grind only
    rw [Eq,AwgnFieldProjection.finSum_add,AwgnFieldProjection.finSum_swap,AwgnFieldProjection.finSum_scale]
    have sub (i : Fin h) : finSum (fun o=>c i*(D i o*A o j))=c i*finSum (fun o=>D i o*A o j) :=
      AwgnFieldProjection.finSum_scale _ _
    simp only [sub]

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
