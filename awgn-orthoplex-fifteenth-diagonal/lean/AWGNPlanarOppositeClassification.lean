import AWGNPlanarNonacuteUnnormalized

namespace AwgnCompletion.PlanarAux
local notation "R" => RatCompletion

def OppositePlanarRays (a b : Point) : Prop :=
  ∃ p q : R,0<p ∧ 0<q ∧ p*a.x+q*b.x=0 ∧ p*a.y+q*b.y=0

theorem collinear_nonacute_nonzero_are_opposite (a b : Point)
    (ha : 0<score a a) (hb : 0<score b b) (H : score a b≤0) (hd : perp a b=0) :
    OppositePlanarRays a b := by
  have X : score a a*b.x=score a b*a.x := by
    have G := congrArg (fun x : R=>x*a.y) hd
    unfold score perp at *
    grind
  have Y : score a a*b.y=score a b*a.y := by
    have G := congrArg (fun x : R=>x*a.x) hd
    unfold score perp at *
    grind
  have neg : score a b<0 := by
    by_cases e : score a b=0
    · have Zx : score a a*b.x=0 := by rw [e,AwgnFieldToolkit.zero_mul] at X; exact X
      have Zy : score a a*b.y=0 := by rw [e,AwgnFieldToolkit.zero_mul] at Y; exact Y
      have x0 : b.x=0 := by grind
      have y0 : b.y=0 := by grind
      unfold score at hb
      grind
    · grind
  exact ⟨-score a b,score a a,by grind,ha,by grind,by grind⟩

theorem three_nonacute_nonzero_positive_span_or_opposite (a b c : Point)
    (ha : 0<score a a) (hb : 0<score b b) (hc : 0<score c c)
    (ab : score a b≤0) (ac : score a c≤0) (bc : score b c≤0) :
    OppositePlanarRays a b ∨ OppositePlanarRays a c ∨ OppositePlanarRays b c ∨
    (perp a b≠0 ∧ ∃ p q r : R,0<p ∧ 0<q ∧ 0<r ∧
      p*a.x+q*b.x+r*c.x=0 ∧ p*a.y+q*b.y+r*c.y=0) := by
  by_cases h : perp a b=0
  · exact Or.inl (collinear_nonacute_nonzero_are_opposite a b ha hb ab h)
  · obtain ⟨p,q,r,hp,hq,hr,hx,hy⟩ := three_nonacute_rays_positive_dependence a b c ab ac bc h
    by_cases P : 0<p
    · by_cases Q : 0<q
      · exact Or.inr (Or.inr (Or.inr ⟨h,p,q,r,P,Q,hr,hx,hy⟩))
      · have Q0 : q=0 := by grind
        exact Or.inr (Or.inl ⟨p,r,P,hr,by grind,by grind⟩)
    · have P0 : p=0 := by grind
      by_cases Q : 0<q
      · exact Or.inr (Or.inr (Or.inl ⟨q,r,Q,hr,by grind,by grind⟩))
      · have Q0 : q=0 := by grind
        have x0 : c.x=0 := by grind
        have y0 : c.y=0 := by grind
        unfold score at hc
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
