import AWGNActualCentroidDecomposition

namespace AwgnCompletion
open AwgnFieldProjection (dot dot_sub dot_comm)
local notation "R" => RatCompletion

theorem moving_normal_amplitude_vanishes {d : Nat}
    (z u p : Nat→Fin d→R) (z0 : Fin d→R) (δ : Nat→R)
    (hz0 : ∃ j,z0 j≠0)
    (hZ : ∀ j,RealConverges (fun t=>z t j) (z0 j))
    (hU : ∀ j,RealConverges (fun t=>u t j) 0)
    (h : ∃ N,∀ t,N≤t→(∀ j,u t j=δ t*z t j+p t j) ∧ dot (z t) (p t)=0) :
    RealConverges δ 0 := by
  let a : R := dot z0 z0/2
  have hq : 0<dot z0 z0 := by
    have H := AwgnFieldProjection.dot_self_nonneg z0
    by_cases E : dot z0 z0=0
    · obtain ⟨i,hi⟩ := hz0
      exact False.elim (hi (AwgnFieldProjection.dot_self_eq_zero z0 E i))
    · grind
  have ha : 0<a := by dsimp [a];grind
  have hn := limit_dot z z z0 z0 hZ hZ
  obtain ⟨A,hA⟩ := hn a ha
  have lower t (ht : A≤t) : a≤dot (z t) (z t) := by
    have H := hA t ht
    dsimp [a] at H ⊢
    grind
  have l := limit_dot z u z0 (fun _=>0) hZ hU
  rw [AwgnFieldProjection.dot_zero_right] at l
  obtain ⟨B,hB⟩ := h
  intro ε hε
  have hp := AwgnFieldToolkit.mul_pos ha hε
  obtain ⟨C,hC⟩ := l (a*ε) hp
  refine ⟨A+B+C,fun t ht=>?_⟩
  obtain ⟨hE,ho⟩ := hB t (by omega)
  have E : u t=fun j=>δ t*z t j+p t j := funext hE
  have J : dot (z t) (u t)=δ t*dot (z t) (z t) := by
    rw [E,AwgnFieldProjection.dot_add_right,ho]
    have Q : dot (z t) (fun j=>δ t*z t j)=δ t*dot (z t) (z t) := by
      unfold dot
      rw [←AwgnFieldProjection.finSum_scale]
      congr
      funext j
      grind
    rw [Q]
    grind
  have H := hC t (by omega)
  dsimp only at H ⊢
  rw [J] at H
  have Z := lower t (by omega)
  have hZ' : 0≤dot (z t) (z t) := by grind
  have bound : a*ε≤ε*dot (z t) (z t) := by
    have P := AwgnFieldToolkit.mul_le_mul_of_nonneg_right Z (AwgnFieldToolkit.le_of_lt hε)
    grind
  constructor
  · by_cases H' : δ t<ε
    · grind
    · have C := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (show ε≤δ t by grind) hZ'
      grind
  · by_cases H' : -δ t<ε
    · grind
    · have C := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (show ε≤ -δ t by grind) hZ'
      grind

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
