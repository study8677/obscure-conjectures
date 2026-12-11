import AWGNSixthAfterConnectedFour

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_pos)

theorem dependent_nonacute_two_rays {d : Nat} (v : Fin 2→Fin d→R)
    (pos : ∀ i,0<dot (v i) (v i)) (off : dot (v 1) (v 0)≤0)
    (dep : ¬CoordinateIndependent v) :
    dot (v 1) (v 0)<0 ∧ ∃ a b : R,0<a ∧ 0<b ∧ ∀ j,a*v 0 j+b*v 1 j=0 := by
  classical
  unfold CoordinateIndependent at dep
  simp only [Classical.not_forall] at dep
  obtain ⟨c,hc,i,hi⟩ := dep
  have eq j : c 0*v 0 j+c 1*v 1 j=0 := by
    have H := hc j
    rwa [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
      AwgnFieldToolkit.add_zero] at H
  have c1 : c 1≠0 := by
    intro H
    have c0 : c 0≠0 := by
      intro K
      apply hi
      refine Fin.cases K (fun j=>?_) i
      have J : j=0 := Fin.ext (by omega)
      rwa [J]
    have E : (fun j=>c 0*v 0 j)=fun _=>0 := by
      funext j
      have T := eq j
      rwa [H,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at T
    have T := congrArg (fun z=>dot (v 0) z) E
    rw [dot_scale_right_real,AwgnFieldProjection.dot_zero_right] at T
    by_cases P : 0<c 0
    · have W := mul_pos P (pos 0)
      grind only
    · have W := mul_pos (show 0< -(c 0) by grind only) (pos 0)
      grind only
  let a := c 0/c 1
  have ar : a*c 1=c 0 := AwgnFieldToolkit.div_mul_cancel c1
  have rel j : a*v 0 j+v 1 j=0 := by
    let u := a*v 0 j+v 1 j
    have G : c 1*u=0 := by
      have E := eq j
      dsimp [u]
      grind only
    have H : (1:R)/c 1*c 1=1 := AwgnFieldToolkit.div_mul_cancel c1
    have G' := congrArg (fun x:R=>((1:R)/c 1)*x) G
    grind only
  have Z : (fun j=>a*v 0 j+v 1 j)=fun _=>0 := funext rel
  have E := congrArg (fun z=>dot (v 0) z) Z
  rw [AwgnFieldProjection.dot_add_right,dot_scale_right_real,dot_comm (v 0) (v 1),AwgnFieldProjection.dot_zero_right] at E
  have pa : 0<a := by
    by_cases ap : 0<a
    · exact ap
    · by_cases az : a=0
      · have V1 : v 1=fun _=>0 := by
          funext j
          have H := rel j
          rwa [az,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] at H
        have P := pos 1
        rw [V1,AwgnFieldProjection.dot_zero_right] at P
        grind only
      · have P := mul_pos (show 0< -a by grind only) (pos 0)
        grind only
  have P := mul_pos pa (pos 0)
  exact ⟨by grind only,a,1,pa,by grind only,fun j=>by have H:=rel j;grind only⟩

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
