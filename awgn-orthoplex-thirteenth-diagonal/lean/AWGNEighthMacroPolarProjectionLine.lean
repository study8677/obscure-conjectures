import AWGNResidualReceiverProjectionIrrelevant
import AWGNEighthTwoMacroCompactDispatch
import AWGNEighthTwoPlaneSelector
import AWGNBoundedMacroTwoPolars

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)

set_option maxHeartbeats 1250000 in
theorem bounded_macro_finite_polar_line_full_edges {h k : Nat}
    (E : Fin h→Fin (h+1)→R) (ei : CoordinateIndependent E)
    (U P : Nat→Fin (h+1)→R) (F : Nat→Fin k→Fin (h+1)→R)
    (p anchor y : Fin (h+1)→R) (f : Fin k→Fin (h+1)→R) (K : R)
    (pL : ∀ j,RealConverges (fun t=>P t j) (p j))
    (fL : ∀ i j,RealConverges (fun t=>F t i j) (f i j))
    (pn : ∀ j,dot (E j) p=0) (yn : ∀ j,dot (E j) y=0)
    (fn : ∀ i j,dot (E j) (f i)=0) (yp : dot anchor y≠0)
    (atP : dot anchor p≤0) (atF : ∀ i,dot anchor (f i)≤0)
    (UF : ∀ i,RelativeScoreTail (fun t=>dot (U t) (F t i)) (fun t=>dot (P t) (F t i)) K) :
    HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (F t)) := by
  let Z : Fin (k+1)→Fin (h+1)→R := Fin.cases p f
  have zn i : ∀ j,dot (E j) (Z i)=0 := Fin.cases pn fn i
  have pol i : dot anchor (Z i)≤0 := Fin.cases atP atF i
  obtain ⟨D,pres,_⟩ := fixed_normal_subspace_dot_compression E ei
  have oneDot (a b : Fin 1→R) : dot a b=a 0*b 0 := by
    unfold dot
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have dyN : D anchor 0≠0 := by
    intro H
    have S : dot y anchor=0 := by rw [←pres _ _ yn,oneDot,H,AwgnFieldToolkit.mul_zero]
    apply yp
    rw [dot_comm]
    exact S
  have dy : (D anchor 0)*(D anchor 0)>0 := by
    by_cases P : 0<D anchor 0
    · exact AwgnFieldToolkit.mul_pos P P
    · have H := AwgnFieldToolkit.mul_pos (show 0< -(D anchor 0) by grind only)
        (show 0< -(D anchor 0) by grind only)
      grind only
  have dd i : D anchor 0*D (Z i) 0≤0 := by
    rw [←oneDot,dot_comm,pres _ _ (zn i),dot_comm]
    exact pol i
  have nonneg i j : 0≤dot (Z i) (Z j) := by
    rw [←pres _ _ (zn i),oneDot]
    by_cases H : 0≤D (Z i) 0*D (Z j) 0
    · exact H
    · have I := AwgnFieldToolkit.mul_pos dy (show 0< -(D (Z i) 0*D (Z j) 0) by grind only)
      have J := AwgnFieldToolkit.mul_nonneg (show 0≤ -(D anchor 0*D (Z i) 0) by have A:=dd i;grind only)
        (show 0≤ -(D anchor 0*D (Z j) 0) by have B:=dd j;grind only)
      grind only
  let M : Nat→Fin (k+1)→Fin (h+1)→R := fun t=>Fin.cases (U t) (F t)
  have lim (i j : Fin (k+1)) : i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (dot (Z i) (Z j)) := by
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
    · exact fun H=>False.elim (H rfl)
    · exact fun _=>relative_score_tail_limit (UF j) (limit_dot _ _ _ _ pL (fL j))
    · intro _
      simpa only [M,Z,Fin.cases_zero,Fin.cases_succ,dot_comm (F _ i) (U _),dot_comm (f i) p]
        using relative_score_tail_limit (UF i) (limit_dot _ _ _ _ pL (fL i))
    · exact fun _=>limit_dot _ _ _ _ (fL i) (fL j)
  have H := target_dot_edges_of_compression M (fun _ (_ : Fin 0)=>0) (fun e=>dot (Z e.1) (Z e.2))
    lim (fun i j _=>by unfold dot;rw [AwgnFieldProjection.finSum_zero_size];exact nonneg i j)
  rwa [Nat.sub_zero] at H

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
