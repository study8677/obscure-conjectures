import AWGNResidualReceiverProjectionIrrelevant
import AWGNEighthTwoMacroCompactDispatch
import AWGNEighthTwoPlaneSelector
import AWGNBoundedMacroTwoPolars

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)

set_option maxHeartbeats 1800000 in
theorem zero_scored_merged_macro_singleton_polar_clique {h k : Nat}
    (E : Fin h→Fin (h+1)→R) (ei : CoordinateIndependent E)
    (U Y : Nat→Fin (h+1)→R) (F : Nat→Fin k→Fin (h+1)→R)
    (y : Fin (h+1)→R) (f : Fin k→Fin (h+1)→R)
    (d : Nat→R) (K : R) (d0 : ∀ t,0≤d t) (dL : RealConverges d 0)
    (yL : ∀ j,RealConverges (fun t=>d t*Y t j) (y j))
    (fL : ∀ i j,RealConverges (fun t=>F t i j) (f i j))
    (yn : ∀ j,dot (E j) y=0)
    (fn : ∀ i j,dot (E j) (f i)=0) (yp : 0<dot y y)
    (UF : ∀ i,RealConverges (fun t=>dot (U t) (F t i)) 0)
    (YF : ∀ t i,dot (Y t) (F t i)≤K) :
    HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (F t)) := by
  let Z : Fin (k+1)→Fin (h+1)→R := Fin.cases (fun _=>0) f
  have zn i : ∀ j,dot (E j) (Z i)=0 := Fin.cases (fun _=>AwgnFieldProjection.dot_zero_right _) fn i
  have pol i : dot y (Z i)≤0 := by
    refine Fin.cases ?_ (fun i=>?_) i
    · simpa only [Z,Fin.cases_zero,AwgnFieldProjection.dot_zero_right] using (AwgnFieldToolkit.le_refl : (0:R)≤0)
    · exact projected_polar_from_diverging_anchor Y (fun t=>F t i) d y (f i) K d0 dL yL (fL i) (fun t=>YF t i)
  obtain ⟨D,pres,_⟩ := fixed_normal_subspace_dot_compression E ei
  have oneDot (a b : Fin 1→R) : dot a b=a 0*b 0 := by
    unfold dot
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have dy : (D y 0)*(D y 0)>0 := by
    rw [←oneDot,pres _ _ yn]
    exact yp
  have dd i : D y 0*D (Z i) 0≤0 := by rw [←oneDot,pres _ _ yn];exact pol i
  have nonneg i j : 0≤dot (Z i) (Z j) := by
    rw [←pres _ _ (zn i),oneDot]
    by_cases H : 0≤D (Z i) 0*D (Z j) 0
    · exact H
    · have I := AwgnFieldToolkit.mul_pos dy (show 0< -(D (Z i) 0*D (Z j) 0) by grind only)
      have J := AwgnFieldToolkit.mul_nonneg (show 0≤ -(D y 0*D (Z i) 0) by have A:=dd i;grind only)
        (show 0≤ -(D y 0*D (Z j) 0) by have B:=dd j;grind only)
      grind only
  let M : Nat→Fin (k+1)→Fin (h+1)→R := fun t=>Fin.cases (U t) (F t)
  have lim (i j : Fin (k+1)) : i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (dot (Z i) (Z j)) := by
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
    · exact fun H=>False.elim (H rfl)
    · intro _
      change RealConverges (fun t=>dot (U t) (F t j))
        (dot (fun _ : Fin (h+1)=>(0:R)) (f j))
      rw [dot_comm (fun _ : Fin (h+1)=>(0:R)),AwgnFieldProjection.dot_zero_right]
      exact UF j
    · intro _
      simpa only [M,Z,Fin.cases_zero,Fin.cases_succ,dot_comm (F _ i) (U _),
        AwgnFieldProjection.dot_zero_right] using UF i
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
