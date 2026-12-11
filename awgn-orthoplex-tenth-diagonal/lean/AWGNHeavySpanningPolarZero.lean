import AWGNTriangleSingletonReferenceBasis
import AWGNTriangleMacroCompactTests
import AWGNCompactMixedScaleProfiles

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent basisVec)

theorem codim_three_normal_basis_polar_zero {n : Nat}
    (W0 : Fin n→Fin (n+3)→R) (e : Fin 3→Fin (n+3)→R) (x : Fin (n+3)→R)
    (Wo : ∀ i,dot (W0 i) (W0 i)=1) (Woo : ∀ i j,i≠j→dot (W0 i) (W0 j)=0)
    (ei : CoordinateIndependent e) (en : ∀ i j,dot (W0 j) (e i)=0)
    (xn : ∀ j,dot (W0 j) x=0) (xe : ∀ i,dot (e i) x=0) :
    x=(fun _=>0) := by
  obtain ⟨Rot,rot⟩ := orthonormal_axes_can_be_canonical W0 Wo Woo
  let E := fun i=>normalTail (Rot.run (e i))
  let X := normalTail (Rot.run x)
  have EInd : CoordinateIndependent E := normal_tail_compresses_independence W0 Rot rot e ei en
  have VX i : dot (E i) X=0 := by
    exact (fixed_normal_tail_preserves_dot W0 Rot rot (e i) x (en i)).trans (xe i)
  obtain ⟨c,eq⟩ := AwgnFieldProjection.basis_spans E EInd X
  have Z : dot X X=0 := by
    conv => lhs; lhs; rw [←eq]
    rw [dot_comm (coordinates E c),AwgnFieldProjection.dot_coordinates]
    have H : (fun i=>c i*dot X (E i))=(fun _=>0) := by
      funext i
      rw [dot_comm X,VX,AwgnFieldToolkit.mul_zero]
    rw [H,AwgnFieldProjection.finSum_zero]
  have dotX : dot x x=0 := (fixed_normal_tail_preserves_dot W0 Rot rot x x xn).symm.trans Z
  exact funext (AwgnFieldProjection.dot_self_eq_zero x dotX)

/-- Several separately balanced heavy components can jointly force a
projected macro's entire compact limit to vanish when their spans fill
the three-dimensional owner complement. -/
theorem codim_three_component_polar_macro_limit {n q : Nat} (k : Fin q→Nat)
    (W0 : Fin n→Fin (n+3)→R) (E : (i : Fin q)→Fin (k i)→Fin (n+3)→R)
    (α : (i : Fin q)→Fin (k i)→R) (pick : Fin 3→Sigma (fun i : Fin q=>Fin (k i)))
    (x : Fin (n+3)→R) (P : Nat→Fin (n+3)→R) (w : Nat→R) (L : R)
    (Wo : ∀ i,dot (W0 i) (W0 i)=1) (Woo : ∀ i j,i≠j→dot (W0 i) (W0 j)=0)
    (_wp : ∀ t,0<w t) (wL : RealConverges w L)
    (pL : ∀ j,RealConverges (fun t=>w t*P t j) (x j))
    (mass : L+coordSize x=1) (xn : ∀ j,dot (W0 j) x=0)
    (ap : ∀ i j,0<α i j) (az : ∀ i,coordinates (E i) (α i)=(fun _=>0))
    (en : ∀ i j l,dot (W0 l) (E i j)=0)
    (ei : CoordinateIndependent (fun i=>E (pick i).1 (pick i).2))
    (polar : ∀ i j,dot (E i j) x≤0) :
    x=(fun _=>0) ∧ L=1 ∧ ∀ j,RealConverges (fun t=>P t j) 0 := by
  have e0 i := positive_dependency_polar_is_orthogonal (E i) (α i) (ap i) (az i) x (polar i)
  have X0 := codim_three_normal_basis_polar_zero W0
    (fun i=>E (pick i).1 (pick i).2) x Wo Woo ei (fun i=>en (pick i).1 (pick i).2) xn
    (fun i=>e0 (pick i).1 (pick i).2)
  have M : coordSize (fun _ : Fin (n+3)=>(0:R))=0 := by
    simp only [coordSize,show realAbs (0:R)=0 by unfold realAbs;split <;> grind only,AwgnFieldProjection.finSum_zero]
  have L1 := mass
  rw [X0,M,AwgnFieldToolkit.add_zero] at L1
  refine ⟨X0,L1,fun j=>?_⟩
  have WL := wL
  have PL := pL j
  rw [L1] at WL
  rw [X0] at PL
  have R' := recovery_limit_when_weight_positive _ _ 1 0 (by grind only) WL PL
  simpa only [show (0:R)/1=0 by grind only] using R'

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
