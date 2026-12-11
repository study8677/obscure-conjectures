import AWGNEighthTwoPlaneSelector
import AWGNDependentPairRelation

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)

theorem two_divergent_macros_two_plane_dichotomy {d k : Nat}
    (M : Nat→Fin k→Fin d→R) (b : Fin k→Fin 2→R)
    (W : Fin 2→Fin 2→R) (pos : ∀ i,0<dot (W i) (W i))
    (off : dot (W 1) (W 0)≤0) (pol : ∀ i j,dot (W i) (b j)≤0)
    (lim : ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (dot (b i) (b j))) :
    HasTargetDotEdges k M ∨
    (dot (W 1) (W 0)<0 ∧
      (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*W 0 j+b*W 1 j=0) ∧
      ∀ i j,dot (W i) (b j)=0) := by
  by_cases independent : CoordinateIndependent W
  · left
    apply two_independent_polar_directions_two_plane M b W independent _ pol lim
    intro i j ne
    have eq (z : Fin 2) : z=0 ∨ z=1 := by
      have p := z.isLt
      rcases Nat.lt_or_ge z.val 1 with l|l
      · exact Or.inl (Fin.ext (by change z.val=0;omega))
      · exact Or.inr (Fin.ext (by change z.val=1;omega))
    rcases eq i with h|h <;> rcases eq j with g|g
    · exact False.elim (ne (h.trans g.symm))
    · rw [h,g,dot_comm];exact off
    · rwa [h,g]
    · exact False.elim (ne (h.trans g.symm))
  · right
    obtain ⟨neg,a,c,ap,cp,eq⟩ := dependent_nonacute_two_rays W pos off independent
    refine ⟨neg,⟨a,c,ap,cp,eq⟩,?_⟩
    intro i j
    have V : (fun l=>a*W 0 l+c*W 1 l)=(fun _=>0) := funext eq
    have D := congrArg (fun x=>dot x (b j)) V
    rw [dot_add_left_real,dot_scale_left_real,dot_scale_left_real] at D
    rw [dot_comm (fun _=>0),AwgnFieldProjection.dot_zero_right] at D
    have pa := pol 0 j
    have pc := pol 1 j
    have ea : dot (W 0) (b j)=0 := by
      by_cases h : dot (W 0) (b j)=0
      · exact h
      · have A := AwgnFieldToolkit.mul_pos ap (show 0< -(dot (W 0) (b j)) by grind only)
        have B := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt cp) (show 0≤ -(dot (W 1) (b j)) by grind only)
        grind only
    have ec : dot (W 1) (b j)=0 := by
      by_cases h : dot (W 1) (b j)=0
      · exact h
      · have A := AwgnFieldToolkit.mul_pos cp (show 0< -(dot (W 1) (b j)) by grind only)
        grind only
    refine Fin.cases ea (fun h=>?_) i
    have H : h.succ=(1:Fin 2) := Fin.ext (by change h.val+1=1;have H:=h.isLt;omega)
    rwa [H]

theorem nonacute_from_polar_to_halfspace {d k : Nat}
    (M : Nat→Fin (k+1)→Fin d→R) (b : Fin (k+1)→Fin 2→R)
    (q : Fin 2→R) (qp : 0<dot q q)
    (side : ∀ i,dot q (b i)≤0)
    (lim : ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (dot (b i) (b j))) :
    HasTargetDotEdges k M := by
  apply one_bounded_macro_two_plane_halfspace M b (fun j=> (-1:R)*q j) _ _ lim
  · rw [dot_scale_left_real,dot_scale_right_real];grind only
  · intro i;rw [dot_scale_left_real];have H:=side i;grind only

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
