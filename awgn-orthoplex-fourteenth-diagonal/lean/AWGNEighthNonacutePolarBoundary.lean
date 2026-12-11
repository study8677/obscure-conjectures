import AWGNSingletonMixedNormalPlane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent)

theorem nonacute_two_polar_span_boundary {d : Nat} (p q v : Fin d→R)
    (pq : dot p q≤0)
    (pv : dot p v≤0) (qv : dot q v≤0) (vP : 0<dot v v)
    (span : ∃ a b:R,0≤a ∧ 0≤b ∧ ∀ j,v j= -(a*p j+b*q j)) :
    (∃ a b : R,0<a ∧ 0<b ∧ ∀ j,v j= -(a*p j+b*q j)) ∨
    (dot p q=0 ∧ ((∃ a:R,0<a ∧ ∀ j,v j= -(a*p j)) ∨
                   (∃ b:R,0<b ∧ ∀ j,v j= -(b*q j)))) := by
  obtain ⟨a,b,a0,b0,J⟩ := span
  by_cases aP : 0<a
  · by_cases bP : 0<b
    · exact Or.inl ⟨a,b,aP,bP,J⟩
    · have bz : b=0 := by grind only
      have E : v=(fun j=>(-a)*p j) := by
        funext j
        have H := J j
        rw [bz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at H
        grind only
      rw [E,dot_scale_right_real,dot_comm q p] at qv
      have z : dot p q=0 := by
        by_cases H : dot p q=0
        · exact H
        · have Z := AwgnFieldToolkit.mul_pos aP (show 0< -(dot p q) by grind only)
          grind only
      exact Or.inr ⟨z,Or.inl ⟨a,aP,fun j=>by rw [E];grind only⟩⟩
  · have az : a=0 := by grind only
    have bP : 0<b := by
      by_cases H : 0<b
      · exact H
      · have bz : b=0 := by grind only
        have G : v=(fun _=>0) := by
          funext j
          have H := J j
          rw [az,bz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at H
          grind only
        rw [G,AwgnFieldProjection.dot_zero_right] at vP
        grind only
    have E : v=(fun j=>(-b)*q j) := by
      funext j
      have H := J j
      rw [az,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] at H
      grind only
    rw [E,dot_scale_right_real] at pv
    have z : dot p q=0 := by
      by_cases H : dot p q=0
      · exact H
      · have Z := AwgnFieldToolkit.mul_pos bP (show 0< -(dot p q) by grind only)
        grind only
    exact Or.inr ⟨z,Or.inr ⟨b,bP,fun j=>by rw [E];grind only⟩⟩

theorem strict_interior_polar_receiver_orthogonal {d : Nat} (p q v f : Fin d→R)
    (a b : R) (ap : 0<a) (bp : 0<b) (mix : ∀ j,v j= -(a*p j+b*q j))
    (pf : dot p f≤0) (qf : dot q f≤0) (vf : dot v f≤0) :
    dot p f=0 ∧ dot q f=0 := by
  have E : v=(fun j=>(-a)*p j+(-b)*q j) := by funext j;rw [mix];grind only
  rw [E,dot_add_left_real,dot_scale_left_real,dot_scale_left_real] at vf
  have A := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt ap) (show 0≤ -(dot p f) by grind only)
  have B := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt bp) (show 0≤ -(dot q f) by grind only)
  constructor
  · by_cases H : dot p f=0
    · exact H
    · have S := AwgnFieldToolkit.mul_pos ap (show 0< -(dot p f) by grind only)
      grind only
  · by_cases H : dot q f=0
    · exact H
    · have S := AwgnFieldToolkit.mul_pos bp (show 0< -(dot q f) by grind only)
      grind only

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
