import AWGNPlanarFiveGeometry

namespace AwgnCompletion.PlanarAux
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_nonneg mul_pos)

theorem planar_gram_dual_identity (a b x y : Point) :
    (perp a b*perp a b)*score x y =
      score b b*(score a x*score a y) + score a a*(score b x*score b y) -
      score a b*(score a x*score b y+score b x*score a y) := by
  unfold perp score
  grind

theorem nonzero_square_positive (a : R) (h : a≠0) : 0<a*a := by
  by_cases q : 0<a
  · exact mul_pos q q
  · have H := mul_pos (show 0< -a by grind) (show 0< -a by grind)
    grind

/-- A common polar cone of two independent, nonacute planar rays is acute. -/
theorem planar_nonacute_rays_acute_polar (a b x y : Point)
    (hab : score a b≤0) (hdet : perp a b≠0)
    (hax : score a x≤0) (hbx : score b x≤0)
    (hay : score a y≤0) (hby : score b y≤0) :
    0≤score x y := by
  have H := planar_gram_dual_identity a b x y
  have Q := nonzero_square_positive _ hdet
  have A := mul_nonneg (show 0≤-(score a x) by grind) (show 0≤-(score a y) by grind)
  have B := mul_nonneg (show 0≤-(score b x) by grind) (show 0≤-(score b y) by grind)
  have C := mul_nonneg (show 0≤-(score a x) by grind) (show 0≤-(score b y) by grind)
  have D := mul_nonneg (show 0≤-(score b x) by grind) (show 0≤-(score a y) by grind)
  have S := mul_nonneg (score_self_nonneg b) (show 0≤score a x*score a y by grind)
  have T := mul_nonneg (score_self_nonneg a) (show 0≤score b x*score b y by grind)
  have U := mul_nonneg (show 0≤-(score a b) by grind)
    (show 0≤score a x*score b y+score b x*score a y by grind)
  by_cases J : 0≤score x y
  · exact J
  · have X := mul_pos Q (show 0< -(score x y) by grind)
    grind

theorem planar_positive_span_polar_zero (a b c x : Point) (p q r : R)
    (hp : 0<p) (hq : 0<q) (hr : 0<r) (hdet : perp a b≠0)
    (hz₁ : p*a.x+q*b.x+r*c.x=0) (hz₂ : p*a.y+q*b.y+r*c.y=0)
    (ha : score a x≤0) (hb : score b x≤0) (hc : score c x≤0) :
    x.x=0 ∧ x.y=0 := by
  have Z₁ : (p*a.x+q*b.x+r*c.x)*x.x=0 := by rw [hz₁,AwgnFieldToolkit.zero_mul]
  have Z₂ : (p*a.y+q*b.y+r*c.y)*x.y=0 := by rw [hz₂,AwgnFieldToolkit.zero_mul]
  have Z : p*score a x+q*score b x+r*score c x=0 := by unfold score; grind
  have A := mul_nonneg (AwgnFieldToolkit.le_of_lt hp) (show 0≤-(score a x) by grind)
  have B := mul_nonneg (AwgnFieldToolkit.le_of_lt hq) (show 0≤-(score b x) by grind)
  have C := mul_nonneg (AwgnFieldToolkit.le_of_lt hr) (show 0≤-(score c x) by grind)
  have ha0 : score a x=0 := by
    by_cases e : score a x=0
    · exact e
    · have V := mul_pos hp (show 0< -(score a x) by grind)
      grind
  have hb0 : score b x=0 := by
    by_cases e : score b x=0
    · exact e
    · have V := mul_pos hq (show 0< -(score b x) by grind)
      grind
  have XD : perp a b*x.x=0 := by
    have J := congrArg (fun u : R=>u*b.y) ha0
    have K := congrArg (fun u : R=>u*a.y) hb0
    unfold perp score at *
    grind
  have YD : perp a b*x.y=0 := by
    have J := congrArg (fun u : R=>u*b.x) ha0
    have K := congrArg (fun u : R=>u*a.x) hb0
    unfold perp score at *
    grind
  constructor <;> grind

/-- Three nonacute planar rays have a nonnegative dependence.  If one
coefficient vanishes, the relation is supported on the other two rays. -/
theorem three_nonacute_rays_positive_dependence (a b c : Point)
    (hab : score a b≤0) (hac : score a c≤0) (hbc : score b c≤0)
    (hdet : perp a b≠0) :
    ∃ p q r : R, 0≤p ∧ 0≤q ∧ 0<r ∧
      p*a.x+q*b.x+r*c.x=0 ∧ p*a.y+q*b.y+r*c.y=0 := by
  let p := -(score b b*(score a c)-score a b*(score b c))
  let q := -(score a a*(score b c)-score a b*(score a c))
  let r := perp a b*perp a b
  have abneg : 0≤ -(score a b) := by grind
  have acneg : 0≤ -(score a c) := by grind
  have bcneg : 0≤ -(score b c) := by grind
  have a0 := score_self_nonneg a
  have b0 := score_self_nonneg b
  have Pa := mul_nonneg b0 acneg
  have Pb := mul_nonneg abneg bcneg
  have Qa := mul_nonneg a0 bcneg
  have Qb := mul_nonneg abneg acneg
  refine ⟨p,q,r,?_,?_,nonzero_square_positive _ hdet,?_,?_⟩
  · dsimp [p]; grind
  · dsimp [q]; grind
  · unfold p q r score perp
    grind
  · unfold p q r score perp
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
