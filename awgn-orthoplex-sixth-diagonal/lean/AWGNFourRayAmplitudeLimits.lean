import AWGNRankOneErrorLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_succ finSum_zero_size)

theorem bounded_abs_product_diverging_factor (x y : Nat→R) (M : R)
    (hy : DivergesPositively y) (h : ∃ N,∀ t,N≤t→realAbs (x t*y t)≤M) :
    RealConverges x 0 := by
  intro ε he
  obtain ⟨J,H⟩ := hy ((realAbs M+1)/ε)
  obtain ⟨N,HN⟩ := h
  have v0 : 0<realAbs M+1 := by have H:=(realAbs_bounds M).1;grind
  have U := inverse_positive_of_positive ε he
  have div0 : 0<(realAbs M+1)/ε := by
    have P := AwgnFieldToolkit.mul_pos v0 U
    grind
  have E := AwgnFieldToolkit.div_mul_cancel (a:=realAbs M+1) (show ε≠0 by grind)
  refine ⟨J+N,fun t ht=>?_⟩
  have Y := H t (by omega)
  have B := HN t (by omega)
  have G := realAbs_bounds (x t*y t)
  have HM := (realAbs_bounds M).2.2
  have pol := AwgnFieldToolkit.mul_pos he (show 0<y t-(realAbs M+1)/ε by grind)
  have yp : 0<y t := by grind
  constructor
  · by_cases X : x t<ε
    · grind
    · have Z := AwgnFieldToolkit.mul_nonneg (show 0≤x t-ε by grind) (AwgnFieldToolkit.le_of_lt yp)
      grind
  · by_cases X : -x t<ε
    · grind
    · have Z := AwgnFieldToolkit.mul_nonneg (show 0≤ -x t-ε by grind) (AwgnFieldToolkit.le_of_lt yp)
      grind

theorem unscaled_divergence_of_weighted_positive_limit
    (w x : Nat→R) (a : R) (ha : 0<a) (hw0 : ∀ t,0<w t)
    (hw : RealConverges w 0) (hx : RealConverges (fun t=>w t*x t) a) :
    DivergesPositively x := by
  intro M
  obtain ⟨N,H⟩ := hx (a/2) (by grind)
  let P := realAbs M+1
  have p0 : 0<P := by have H:=(realAbs_bounds M).1;dsimp [P];grind
  have A := AwgnFieldToolkit.mul_pos (show 0<a/2 by grind) (inverse_positive_of_positive _ p0)
  obtain ⟨J,G⟩ := hw ((a/2)/P) (by grind)
  have Ec := AwgnFieldToolkit.div_mul_cancel (a:=a/2) (show P≠0 by grind)
  refine ⟨J+N,fun t ht=>?_⟩
  have X := (H t (by omega)).2
  have W := (G t (by omega)).1
  have pos := hw0 t
  have Y := AwgnFieldToolkit.mul_pos p0 (show 0<(a/2)/P-w t by grind)
  by_cases E : M<x t
  · exact E
  · have pM : M≤P := by have H:=(realAbs_bounds M).2.2;dsimp [P];grind
    have B := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt pos) (show 0≤P-x t by grind)
    grind

theorem finite_two_mass_identity (α : Fin 2→R) : finSum α=α 0+α 1 := by
  rw [finSum_succ,finSum_succ,finSum_zero_size,AwgnFieldToolkit.add_zero]
  rfl

theorem opposite_weighted_amplitude_diverges (α : Nat→Fin 2→R) (h : Nat→Fin 2→R)
    (hm : ∀ t,finSum (α t)=1)
    (hz : ∀ t,finSum (fun i=>α t i*h t i)=0)
    (h0 : DivergesPositively (fun t=>h t 0))
    (h1 : DivergesPositively (fun t=> -h t 1)) :
    DivergesPositively (fun t=>α t 0*h t 0) := by
  intro M
  let P := 2*(realAbs M+1)
  obtain ⟨N,H⟩ := h0 P
  obtain ⟨J,G⟩ := h1 P
  refine ⟨N+J,fun t ht=>?_⟩
  have m := hm t
  have z := hz t
  rw [finite_two_mass_identity] at m z
  have g := G t (by omega)
  have smallh := H t (by omega)
  have mp := (realAbs_bounds M).2.2
  by_cases E : 1/2≤α t 0
  · have Pp := AwgnFieldToolkit.mul_pos (show 0<(1/2:R) by grind) (show 0<h t 0-P by grind)
    have A := AwgnFieldToolkit.mul_nonneg (show 0≤α t 0-1/2 by grind) (show 0≤h t 0 by
      have x:=(realAbs_bounds M).1;dsimp [P] at smallh;grind)
    dsimp [P] at Pp
    grind
  · have Pp := AwgnFieldToolkit.mul_pos (show 0<(1/2:R) by grind) (show 0< -h t 1-P by grind)
    have A := AwgnFieldToolkit.mul_nonneg (show 0≤α t 1-1/2 by grind) (show 0≤ -h t 1 by
      have x:=(realAbs_bounds M).1;dsimp [P] at g;grind)
    dsimp [P] at Pp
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
