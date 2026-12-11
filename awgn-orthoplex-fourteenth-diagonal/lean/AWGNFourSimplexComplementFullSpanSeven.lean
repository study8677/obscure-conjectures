import AWGNAnyOrthogonalThreeFamilyFullSpanSeven
import AWGNOmitFamilyIndex
import AWGNThreeGuardSeparatedFace

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)

private theorem positive_tail_annihilates_first {d k : Nat}
    (A : Fin (k+1)→Fin d→R) (l : Fin (k+1)→R)
    (lp : 0<l 0) (lz : coordinates A l=(fun _=>0))
    (x : Fin d→R) (xt : ∀ j : Fin k,dot (A j.succ) x=0) :
    ∀ j,dot (A j) x=0 := by
  intro j
  refine Fin.cases ?_ xt j
  have H := congrArg (dot x) lz
  rw [AwgnFieldProjection.dot_coordinates,AwgnFieldProjection.dot_zero_right,AwgnFieldProjection.finSum_succ] at H
  have zeros : (fun j : Fin k=>l j.succ*dot x (A j.succ))=(fun _=>0) := by
    funext j
    rw [dot_comm x,xt,AwgnFieldToolkit.mul_zero]
  rw [zeros,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] at H
  have inv := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show l 0≠0 by grind only)
  have E := congrArg (fun b:R=>b*(1/l 0)) H
  rw [dot_comm]
  grind only

private theorem four_simplex_complement_dot {d : Nat} (a : Fin 4→Nat)
    (A : (i : Fin 4)→Fin (a i+1)→Fin d→R)
    (i : Fin 4) (j : Fin 3)
    (l : Fin (a (omitFamilyIndex i j)+1)→R)
    (lp : 0<l 0) (lz : coordinates (A (omitFamilyIndex i j)) l=(fun _=>0))
    (x : Fin d→R)
    (xt : ∀ u : Fin (a (omitFamilyIndex i j)),dot (A (omitFamilyIndex i j) u.succ) x=0)
    (xi : ∀ u,dot (A i u) x=0)
    (xr : ∀ w : Fin 2,∀ u,dot (A (omitFamilyIndex i (omitFamilyIndex j w)) u) x=0) :
    ∀ g u,dot (A g u) x=0 := by
  intro g
  rcases omitFamilyIndex_covers i g with h|⟨k,h⟩
  · subst g
    exact xi
  · subst g
    rcases omitFamilyIndex_covers j k with h|⟨w,h⟩
    · subst k
      exact positive_tail_annihilates_first _ _ lp lz x xt
    · subst k
      exact xr w

theorem four_simplex_complement_full_span_seven {n : Nat} (a : Fin 4→Nat)
    (A : (i : Fin 4)→Fin (a i+1)→Fin (n+7)→R)
    (D : Fin 3→Fin (n+7)→R) (W : Fin n→Fin (n+7)→R)
    (pick : Fin 4→Sigma (fun i : Fin 4=>Fin (a i+1)))
    (WI : CoordinateIndependent W) (DI : CoordinateIndependent D)
    (EI : CoordinateIndependent (fun i=>A (pick i).1 (pick i).2))
    (wv : ∀ i j,dot (W i) (A (pick j).1 (pick j).2)=0)
    (wd : ∀ i j,dot (W i) (D j)=0)
    (ed : ∀ i j,dot (A (pick i).1 (pick i).2) (D j)=0)
    (i : Fin 4) (j : Fin 3) (u w e : Fin 3) (uw : u≠w) (ue : u≠e) (we : w≠e)
    (l : Fin (a (omitFamilyIndex i j)+1)→R)
    (lp : 0<l 0) (lz : coordinates (A (omitFamilyIndex i j)) l=(fun _=>0))
    (x : Fin (n+7)→R) (xw : ∀ i,dot (W i) x=0)
    (xt : ∀ p : Fin (a (omitFamilyIndex i j)),dot (A (omitFamilyIndex i j) p.succ) x=0)
    (xi : ∀ p,dot (A i p) x=0)
    (xr : ∀ r : Fin 2,∀ p,dot (A (omitFamilyIndex i (omitFamilyIndex j r)) p) x=0)
    (xD : dot (D e) x=0) (xG : ∀ r,dot (D (twoGuardFace u w r)) x=0) :
    x=(fun _=>0) := by
  have xx := four_simplex_complement_dot a A i j l lp lz x xt xi xr
  have dd k : dot (D k) x=0 := by
    rcases two_guard_face_covers uw ue we k with h|⟨r,h⟩
    · rw [h]
      exact xD
    · rw [←h]
      exact xG r
  exact any_orthogonal_three_family_full_span_seven (e:=4) (b:=3) (by decide)
    W (fun j=>A (pick j).1 (pick j).2) D WI EI DI wv wd ed x xw (fun j=>xx (pick j).1 (pick j).2) dd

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
