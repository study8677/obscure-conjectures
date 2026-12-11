import AWGNExponentialLower

namespace AwgnCompletion.PlanarAux
local notation "R" => RatCompletion

structure Point where
  x : R
  y : R

def score (a b : Point) : R := a.x*b.x+a.y*b.y

def bar (p : R) (a c : Point) : Point :=
  ⟨p*a.x+(1-p)*c.x, p*a.y+(1-p)*c.y⟩

theorem bar_score (p : R) (a c z : Point) :
    score (bar p a c) z = p*score a z+(1-p)*score c z := by
  unfold score bar
  grind

theorem bar_score_le (p C : R) (a c z : Point)
    (h0 : 0≤p) (h1 : p≤1) (ha : score a z≤C) (hc : score c z≤C) :
    score (bar p a c) z≤C := by
  rw [bar_score]
  have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left ha h0
  have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hc (show 0≤1-p by grind)
  grind

theorem cancel_x (a c : Point) (ha : 0<a.x) (hc : c.x<0) :
    ∃ p : R, 0≤p ∧ p≤1 ∧ (bar p a c).x=0 := by
  let den := a.x-c.x
  have hd : 0<den := by dsimp [den]; grind
  let p := -c.x/den
  have hdne : den≠0 := by grind
  have E : p*den = -c.x := AwgnFieldToolkit.div_mul_cancel hdne
  have L : 0≤p := by
    by_cases h : 0≤p
    · exact h
    · have P := AwgnFieldToolkit.mul_pos (show 0< -p by grind) hd
      grind
  have U : p≤1 := by
    by_cases h : p≤1
    · exact h
    · have P := AwgnFieldToolkit.mul_pos (show 0< p-1 by grind) hd
      dsimp [den] at E P
      grind
  refine ⟨p,L,U,?_⟩
  dsimp [bar]
  dsimp [den] at E
  grind

/-- Quantitative convex cancellation, without comparing anchor norms. -/
theorem opposite_x_pair_bar (a b c d : Point) (C T : R)
    (ha : 0<a.x) (hc : c.x<0) (hT : 0<T)
    (hb : T≤b.y) (hd : T≤-d.y)
    (hab : score a b≤C) (hcb : score c b≤C)
    (had : score a d≤C) (hcd : score c d≤C) :
    ∃ p : R, 0≤p ∧ p≤1 ∧
      (bar p a c).x=0 ∧
      -C≤(bar p a c).y*T ∧ (bar p a c).y*T≤C := by
  obtain ⟨p,L,U,hx⟩ := cancel_x a c ha hc
  let w := bar p a c
  have B : w.y*b.y≤C := by
    have H := bar_score_le p C a c b L U hab hcb
    change w.x*b.x+w.y*b.y≤C at H
    change w.x=0 at hx
    grind
  have D : w.y*d.y≤C := by
    have H := bar_score_le p C a c d L U had hcd
    change w.x*d.x+w.y*d.y≤C at H
    change w.x=0 at hx
    grind
  have H : 0≤C := by
    by_cases g : 0≤w.y
    · have P := AwgnFieldToolkit.mul_nonneg g (show 0≤b.y by grind)
      grind
    · have P := AwgnFieldToolkit.mul_nonneg (show 0≤-w.y by grind) (show 0≤-d.y by grind)
      grind
  refine ⟨p,L,U,hx,?_,?_⟩
  · by_cases h : 0≤w.y
    · have P := AwgnFieldToolkit.mul_nonneg h (AwgnFieldToolkit.le_of_lt hT)
      grind
    · have P := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hd (show 0≤-w.y by grind)
      grind
  · by_cases h : 0≤w.y
    · exact AwgnFieldToolkit.le_trans (AwgnFieldToolkit.mul_le_mul_of_nonneg_left hb h) B
    · have P := AwgnFieldToolkit.mul_nonneg (show 0≤-w.y by grind) (AwgnFieldToolkit.le_of_lt hT)
      grind

end AwgnCompletion.PlanarAux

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
