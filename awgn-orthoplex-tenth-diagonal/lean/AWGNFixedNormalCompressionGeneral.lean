import AWGNGenericHeadRotation
import AWGNPolarProjectionDominance

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)

theorem fixed_normal_subspace_dot_compression {n d : Nat} (W : Fin n→Fin (n+d)→R)
    (hi : CoordinateIndependent W) :
    ∃ Q : (Fin (n+d)→R)→Fin d→R,
      (∀ x y,(∀ i,dot (W i) x=0)→dot (Q x) (Q y)=dot x y) ∧
      ∀ {m : Nat} (E : Fin m→Fin (n+d)→R), (∀ i j,dot (W j) (E i)=0)→
      CoordinateIndependent E→CoordinateIndependent (fun i=>Q (E i)) := by
  obtain ⟨J,Jn,_⟩ := canonical_head_polar_transport W hi
  let Q := fun (x : Fin (n+d)→R) (l : Fin d)=>J.run x (Fin.natAdd n l)
  have dots x y (nx : ∀ i,dot (W i) x=0) : dot (Q x) (Q y)=dot x y := by
    have H:=J.dot_preserve x y
    unfold dot at H
    rw [AwgnFieldProjection.finSum_partition] at H
    have E : (fun i : Fin n=>J.run x (Fin.castAdd d i)*J.run y (Fin.castAdd d i))=(fun _=>0) := by
      funext i
      rw [Jn x nx,AwgnFieldToolkit.zero_mul]
    rw [E,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add] at H
    exact H
  refine ⟨Q,dots,?_⟩
  intro m E En Ei c hz i
  have Ji := fixed_map_preserves_frame_independence J E Ei
  apply Ji c _ i
  intro j
  refine Fin.addCases (fun j=>?_) (fun j=>hz j) j
  have H : (fun u=>c u*J.run (E u) (Fin.castAdd d j))=(fun _=>0) := by
    funext t
    rw [Jn (E t) (fun i=>En t i),AwgnFieldToolkit.mul_zero]
  rw [H,AwgnFieldProjection.finSum_zero]

theorem one_extra_reference_for_normal_compression {n d : Nat}
    (W : Fin n→Fin ((n+1)+d)→R) (a : Fin ((n+1)+d)→R)
    (Wi : CoordinateIndependent W) (ap : 0<dot a a) (an : ∀ j,dot (W j) a=0) :
    let E := joinVectors W (fun _ : Fin 1=>a)
    CoordinateIndependent E ∧
      ∀ x : Fin ((n+1)+d)→R,(∀ j,dot (W j) x=0)→dot a x=0→∀ j,dot (E j) x=0 := by
  intro E
  refine ⟨AwgnFieldProjection.independent_orthogonal_join W (fun _ : Fin 1=>a) Wi
      (one_row_independent_of_positive a ap) (fun i _=>an i),?_⟩
  intro x Wn ax j
  refine Fin.addCases (fun u=>?_) (fun _=>?_) j
  · simpa only [E,joinVectors,Fin.addCases_left] using Wn u
  · simpa only [E,joinVectors,Fin.addCases_right] using ax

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
