import AWGNTriangleSingletonNormalSolve

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)

set_option maxHeartbeats 1900000 in
theorem moving_normal_square_basis_exact_tail {n d : Nat}
    (W : Nat→Fin n→Fin (n+d)→R) (W0 : Fin n→Fin (n+d)→R)
    (A : Nat→Fin d→Fin (n+d)→R) (A0 : Fin d→Fin (n+d)→R)
    (X : Nat→Fin (n+d)→R) (x : Fin (n+d)→R) (v : Fin d→R)
    (wi : CoordinateIndependent W0) (ai : CoordinateIndependent A0)
    (wn : ∀ i j,dot (W0 i) (A0 j)=0)
    (wL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (aL : ∀ i j,RealConverges (fun t=>A t i j) (A0 i j))
    (xL : ∀ j,RealConverges (fun t=>X t j) (x j))
    (normalA : ∀ t i j,dot (W t i) (A t j)=0)
    (normalX : ∀ t i,dot (W t i) (X t)=0)
    (rep : coordinates A0 v=x) :
    ∃ J : Nat,∃ B : Nat→Fin d→R,(∀ i,RealConverges (fun t=>B t i) (v i)) ∧
      ∀ t,coordinates (A (t+J)) (B t)=X (t+J) := by
  let N := fun t=>joinVectors (W t) (A t)
  let N0 := joinVectors W0 A0
  let K : Fin (n+d)→R := Fin.addCases (motive:=fun _=>R) (fun _=>0) v
  have Ni : CoordinateIndependent N0 :=
    AwgnFieldProjection.independent_orthogonal_join W0 A0 wi ai wn
  have NL (i : Fin (n+d)) j : RealConverges (fun t=>N t i j) (N0 i j) := by
    refine Fin.addCases (motive:=fun i=>RealConverges (fun t=>N t i j) (N0 i j)) ?_ ?_ i
    · intro l;simpa only [N,N0,joinVectors,Fin.addCases_left] using wL l j
    · intro l;simpa only [N,N0,joinVectors,Fin.addCases_right] using aL l j
  have RK : coordinates N0 K=x := by
    rw [←rep]
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_partition (m:=n) (k:=d)]
    simp only [N0,K,joinVectors,Fin.addCases_left,Fin.addCases_right,
      AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
  obtain ⟨J,c,cL,cEq⟩ := moving_square_basis_exact_tail N N0 X x K Ni NL xL RK
  let B := fun t i=>c t (Fin.natAdd n i)
  let D := fun t i=>c t (Fin.castAdd d i)
  have E t : (fun j=>coordinates (W (t+J)) (D t) j+coordinates (A (t+J)) (B t) j)=X (t+J) := by
    rw [←cEq t]
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_partition (m:=n) (k:=d)]
    simp only [N,joinVectors,Fin.addCases_left,Fin.addCases_right,D,B]
  refine ⟨J,B,fun i=>by simpa only [B,K,Fin.addCases_right] using cL (Fin.natAdd n i),fun t=>?_⟩
  let L := coordinates (W (t+J)) (D t)
  let Rm := coordinates (A (t+J)) (B t)
  have L0 i : dot (W (t+J) i) L=0 := by
    have D0 : dot (W (t+J) i) Rm=0 := by
      unfold Rm
      rw [AwgnFieldProjection.dot_coordinates]
      simp only [normalA,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
    have H := congrArg (dot (W (t+J) i)) (E t)
    change dot _ (fun j=>L j+Rm j)=_ at H
    rw [AwgnFieldProjection.dot_add_right,D0,AwgnFieldToolkit.add_zero,normalX] at H
    exact H
  have Null : dot L L=0 := by
    change dot L (coordinates (W (t+J)) (D t))=0
    rw [AwgnFieldProjection.dot_coordinates]
    simp only [dot_comm L, L0,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
  have F : L=(fun _=>0) := funext (AwgnFieldProjection.dot_self_eq_zero _ Null)
  have out := E t
  change (fun j=>L j+Rm j)=_ at out
  simpa only [F,AwgnFieldToolkit.zero_add] using out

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
