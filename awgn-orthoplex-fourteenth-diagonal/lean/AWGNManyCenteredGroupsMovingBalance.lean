import AWGNCenteredGroupSignedBlock
import AWGNMovingIndependentProbeCancel

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt div_mul_cancel)

private theorem div_one_r (x : R) : x/(1:R)=x := by
  have e := div_mul_cancel (a:=x) (show (1:R)≠0 by grind only)
  grind only

private theorem row_addition_coordinates {a b d : Nat} (A : Fin a→Fin d→R) (α : Fin a→R)
    (D : Fin b→Fin a→R) (u : Fin b→R) (j : Fin d) :
    coordinates A (fun i=>α i+finSum (fun k=>u k*D k i)) j =
      coordinates A α j+coordinates (fun k=>coordinates A (D k)) u j := by
  have h := centered_group_linear_calibration_add A α D u 1 (by grind only) j
  simpa only [div_one_r,Lean.Grind.Semiring.one_mul] using h

set_option maxHeartbeats 15000000 in
theorem moving_many_centered_groups_balance {a b h d : Nat}
    (A : Nat→Fin a→Fin d→R)
    (owner : Fin a→Option (Fin b)) (ref : Nat→Fin a→R)
    (rp : ∀ t i,0<ref t i)
    (E : Fin b→Fin d→R) (F : Fin h→Fin d→R)
    (u : Fin d→R) (mass : Fin b→R) (mp : ∀ i,0<mass i)
    (D : Nat→Fin h→Fin a→R)
    (ei : CoordinateIndependent (joinVectors E F))
    (aL : ∀ j,RealConverges
      (fun t=>coordinates (A t) (fun i=>if owner i=none then ref t i else 0) j) (u j))
    (eL : ∀ k j,RealConverges
      (fun t=>coordinates (A t) (fun i=>if owner i=some k then ref t i else 0) j) (E k j))
    (fL : ∀ k j,RealConverges (fun t=>coordinates (A t) (D t k) j) (F k j))
    (bound : ∀ k i,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (D t k i/ref t i)≤M)
    (balance : coordinates E mass=(fun j=> -(u j))) :
    ∃ J : Nat,∃ θ : Nat→Fin a→R,
      (∀ t i,0<θ t i) ∧
      (∀ i,RealConverges (fun t=>θ t i/ref (t+J) i) ((owner i).elim 1 mass)) ∧
      (∀ t i,dot (joinVectors E F i) (coordinates (A (t+J)) (θ t))=0) ∧
      (∀ j,RealConverges (fun t=>coordinates (A (t+J)) (θ t) j) 0) := by
  classical
  let anch := fun t i=>if owner i=none then ref t i else 0
  let others := fun t k i=>if owner i=some k then ref t i else 0
  let U := fun t=>coordinates (A t) (anch t)
  let C := fun t=>joinVectors (fun k=>coordinates (A t) (others t k)) (fun k=>coordinates (A t) (D t k))
  let M : Fin (b+h)→R := Fin.addCases mass (fun _ : Fin h=>0)
  have CL k j : RealConverges (fun t=>C t k j) (joinVectors E F k j) :=
    Fin.addCases (motive:=fun k=>RealConverges (fun t=>C t k j) (joinVectors E F k j))
      (fun k=>by simpa only [C,joinVectors,Fin.addCases_left] using eL k j)
      (fun k=>by simpa only [C,joinVectors,Fin.addCases_right] using fL k j) k
  have baseEq : coordinates (joinVectors E F) M=(fun j=> -(u j)) := by
    funext j
    rw [AwgnFieldProjection.join_coordinates]
    have l : (fun k=>M (Fin.castAdd h k))=mass := funext (fun k=>Fin.addCases_left k)
    have r : (fun k=>M (Fin.natAdd b k))=(fun _=>0) := funext (fun k=>Fin.addCases_right k)
    rw [l,r]
    simp only [coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
    exact congrFun balance j
  obtain ⟨J,c,cL,orth,van⟩ := moving_independent_probe_cancel C (joinVectors E F) U u M ei CL aL baseEq
  let p t k := c t (Fin.castAdd h k)
  let q t k := c t (Fin.natAdd b k)
  have pL k : RealConverges (fun t=>p t k) (mass k) := by
    simpa only [p,M,Fin.addCases_left] using cL (Fin.castAdd h k)
  have qL k : RealConverges (fun t=>q t k) 0 := by
    simpa only [q,M,Fin.addCases_right] using cL (Fin.natAdd b k)
  let baseWt t i := (owner i).elim 1 (p t)*ref (t+J) i
  let off t i := finSum (fun k=>q t k*D (t+J) k i)
  let theta t i := baseWt t i+off t i
  have rr t i : baseWt t i=anch (t+J) i+finSum (fun k=>p t k*others (t+J) k i) := by
    cases eq : owner i with
    | none =>
      have z : (fun k=>p t k*others (t+J) k i)=(fun _=>0) := by
        funext k
        have ne : (none : Option (Fin b))≠some k := by intro h;cases h
        simp only [others,eq,ne,ite_false,AwgnFieldToolkit.mul_zero]
      simp only [baseWt,anch,eq,ite_true,Option.elim,Lean.Grind.Semiring.one_mul,z,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero]
    | some l =>
      have z : (fun k=>p t k*others (t+J) k i)=(fun k=>if k=l then p t k*ref (t+J) i else 0) := by
        funext k
        by_cases eq' : k=l
        · subst k
          simp only [others,eq,ite_true]
        · have ne : Option.some l≠some k := fun h=>eq' (Option.some.inj h.symm)
          simp only [others,eq,ne,ite_false,eq',AwgnFieldToolkit.mul_zero]
      simp only [baseWt,anch,eq,ite_false,Option.some_ne_none,Option.elim,z,AwgnFieldProjection.finSum_single,AwgnFieldToolkit.zero_add]
  have Eq t j : coordinates (A (t+J)) (theta t) j=U (t+J) j+coordinates (C (t+J)) (c t) j := by
    rw [show theta t=(fun i=>baseWt t i+finSum (fun k=>q t k*D (t+J) k i)) from rfl,row_addition_coordinates]
    rw [show baseWt t=(fun i=>anch (t+J) i+finSum (fun k=>p t k*others (t+J) k i)) from funext (rr t),row_addition_coordinates]
    rw [show C (t+J)=joinVectors (fun k=>coordinates (A (t+J)) (others (t+J) k))
      (fun k=>coordinates (A (t+J)) (D (t+J) k)) from rfl,AwgnFieldProjection.join_coordinates]
    change U (t+J) j+coordinates _ (p t) j+coordinates _ (q t) j=
      U (t+J) j+(coordinates _ (p t) j+coordinates _ (q t) j)
    grind only
  have limR i : RealConverges (fun t=>baseWt t i/ref (t+J) i) ((owner i).elim 1 mass) := by
    have eq t : baseWt t i/ref (t+J) i=(owner i).elim 1 (p t) := by
      have n : ref (t+J) i≠0 := by have h:=rp (t+J) i;grind only
      have h := div_mul_cancel (a:=baseWt t i) n
      have h' := div_mul_cancel (a:=(1:R)) n
      dsimp only [baseWt] at h
      grind only
    simp only [eq]
    cases x : owner i with
    | none => exact limit_const _
    | some k => exact pL k
  have limOff i : RealConverges (fun t=>off t i/ref (t+J) i) 0 := by
    obtain ⟨res,_⟩ := many_atom_correction_positive (fun _=>1) (fun t=>ref (t+J))
      (fun t=>D (t+J)) q (fun _=>by grind only) (fun t=>rp (t+J)) qL
      (fun k i=>by obtain ⟨M,Mp,N,H⟩ := bound k i
                   exact ⟨M,Mp,N,fun t ht=>by simpa only [Lean.Grind.Semiring.one_mul] using H (t+J) (by omega)⟩)
    simpa only [off,div_one_r] using res i
  have ratio i : RealConverges (fun t=>theta t i/ref (t+J) i) ((owner i).elim 1 mass) := by
    have eq t : theta t i/ref (t+J) i=baseWt t i/ref (t+J) i+off t i/ref (t+J) i := by
      have n : ref (t+J) i≠0 := by have h:=rp (t+J) i;grind only
      have h := div_mul_cancel (a:=theta t i) n
      have h' := div_mul_cancel (a:=baseWt t i) n
      have h'' := div_mul_cancel (a:=off t i) n
      have g := div_mul_cancel (a:=(1:R)) n
      dsimp only [theta] at h
      grind only
    have h := limit_add _ _ _ _ (limR i) (limOff i)
    simpa only [eq,AwgnFieldToolkit.add_zero] using h
  have tgt i : 0<(owner i).elim 1 mass := by cases e : owner i with
    | none => exact (show (0:R)<1 by grind only)
    | some k => exact mp k
  obtain ⟨N,H⟩ := general_finite_common_tail (fun t i=>0<theta t i/ref (t+J) i)
    (fun i=>limit_strict_positive_eventually (ratio i) (tgt i))
  let θ := fun t=>theta (t+N)
  have e t : t+(N+J)=t+N+J := by omega
  refine ⟨N+J,θ,?_,?_,?_,?_⟩
  · intro t i
    have h := H (t+N) (by omega) i
    have m := AwgnFieldToolkit.mul_pos h (rp (t+N+J) i)
    rwa [div_mul_cancel (by have k:=rp (t+N+J) i;grind only)] at m
  · intro i
    simpa only [e,θ] using convergence_after_common_tail _ _ (ratio i) N
  · intro t i
    have h₀ : coordinates (A (t+(N+J))) (θ t)=(fun j=>U (t+N+J) j+coordinates (C (t+N+J)) (c (t+N)) j) := by
      rw [e]
      exact funext (Eq (t+N))
    rw [h₀]
    exact orth (t+N) i
  · intro j
    simpa only [e,θ,Eq] using convergence_after_common_tail _ _ (van j) N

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
