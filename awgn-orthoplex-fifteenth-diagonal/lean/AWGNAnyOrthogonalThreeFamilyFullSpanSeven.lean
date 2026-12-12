import AWGNFourteenthFivePairsTwoRegularSelectedSevenResidual
import AWGNTenthRemainingTallInventory

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)

set_option maxHeartbeats 3800000 in
theorem any_orthogonal_three_family_full_span_seven {n e b : Nat} (nb : e+b=7)
    (W : Fin n→Fin (n+7)→R) (V : Fin e→Fin (n+7)→R)
    (D : Fin b→Fin (n+7)→R) (WI : CoordinateIndependent W)
    (VI : CoordinateIndependent V) (DI : CoordinateIndependent D)
    (wv : ∀ i j,dot (W i) (V j)=0) (wd : ∀ i j,dot (W i) (D j)=0)
    (vd : ∀ i j,dot (V i) (D j)=0) (x : Fin (n+7)→R)
    (xw : ∀ i,dot (W i) x=0) (xv : ∀ i,dot (V i) x=0) (xd : ∀ i,dot (D i) x=0) :
    x=(fun _=>0) := by
  let H := joinVectors W V
  let G := joinVectors H D
  have HI : CoordinateIndependent H := AwgnFieldProjection.independent_orthogonal_join W V WI VI wv
  have hd i j : dot (H i) (D j)=0 := Fin.addCases (motive:=fun i=>dot (H i) (D j)=0)
    (fun i=>by simpa only [H,joinVectors,Fin.addCases_left] using wd i j)
    (fun i=>by simpa only [H,joinVectors,Fin.addCases_right] using vd i j) i
  have GI : CoordinateIndependent G := AwgnFieldProjection.independent_orthogonal_join H D HI DI hd
  have hx i : dot (H i) x=0 := Fin.addCases (motive:=fun i=>dot (H i) x=0)
    (fun i=>by simpa only [H,joinVectors,Fin.addCases_left] using xw i)
    (fun i=>by simpa only [H,joinVectors,Fin.addCases_right] using xv i) i
  have gx i : dot x (G i)=0 := by
    rw [dot_comm]
    exact Fin.addCases (motive:=fun i=>dot (G i) x=0)
      (fun i=>by simpa only [G,joinVectors,Fin.addCases_left] using hx i)
      (fun i=>by simpa only [G,joinVectors,Fin.addCases_right] using xd i) i
  have de : n+e+b=n+7 := by omega
  have univ (m : Nat) (G : Fin m→Fin (n+7)→R) (im : CoordinateIndependent G)
      (zero : ∀ i,dot x (G i)=0) (eq : m=n+7) : x=(fun _=>0) := by
    subst m
    obtain ⟨c,hc⟩ := AwgnFieldProjection.basis_spans G im x
    have Z := congrArg (dot x) hc
    rw [AwgnFieldProjection.dot_coordinates] at Z
    have zz : (fun i=>c i*dot x (G i))=(fun _=>0) := by funext i;rw [zero,AwgnFieldToolkit.mul_zero]
    rw [zz,AwgnFieldProjection.finSum_zero] at Z
    exact funext (AwgnFieldProjection.dot_self_eq_zero x Z.symm)
  exact univ _ G GI gx de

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
