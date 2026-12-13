import ChordSeparation

namespace A359009.DigonCutCertificate

open Lean.Grind Std A401089 ComplexPair SupportFourier SupportGeometry UnlabelledChords
open A359009.RadicalPower A359009.ChordSeparation OrderedRing
attribute [local instance] Ring.intCast Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def cutNormal (a b c d : ComplexPair R) : ComplexPair R := a+b-c-d
def cutHeight (a b c d : ComplexPair R) : R :=
  2*(dot a b-dot c d)-dot (a+b) (cutNormal a b c d)
def discriminant (a b c d : ComplexPair R) : R :=
  norm (cutNormal a b c d)*norm (b-a)-cutHeight a b c d*cutHeight a b c d

theorem cut_equation (a b c d x : ComplexPair R)
    (ha : residual a b x=0) (hc : residual c d x=0) :
    dot (x-(a+b)) (cutNormal a b c d)=cutHeight a b c d := by
  have E := radical_residual a b c d x
  rw [ha,hc] at E
  change 0-0=2*(dot x (cutNormal a b c d)-2*(dot a b-dot c d)) at E
  rw [dot_sub]
  unfold cutHeight
  grind

theorem transverse_square (a b c d x : ComplexPair R)
    (ha : residual a b x=0) (hc : residual c d x=0) :
    let s := dot (x-(a+b)) (quarter (cutNormal a b c d))
    s*s=discriminant a b c d := by
  have H := dot_sq_decomp (x-(a+b)) (cutNormal a b c d)
  rw [radial_eq a b x ha,cut_equation a b c d x ha hc] at H
  exact H

theorem disjoint_of_negative (a b c d : ComplexPair R) (h : discriminant a b c d<0) :
    ¬ ∃ x, residual a b x=0 ∧ residual c d x=0 := by
  rintro ⟨x,ha,hc⟩
  have H := transverse_square a b c d x ha hc
  dsimp only at H
  have Z := sq_nonneg (a:=dot (x-(a+b)) (quarter (cutNormal a b c d)))
  rw [Semiring.pow_two,H] at Z
  grind

def margin (a b c d L : ComplexPair R) (u : R) : R :=
  norm (cutNormal a b c d)*u-cutHeight a b c d*dot (cutNormal a b c d) L

/-- A positive margin exceeding the transverse term bounds every crossing
on the retained side of the oriented line, without computing square roots. -/
theorem crossing_below_cut (a b c d L x : ComplexPair R) (u : R)
    (ha : residual a b x=0) (hc : residual c d x=0)
    (hn : 0<norm (cutNormal a b c d))
    (hpos : 0<margin a b c d L u)
    (hgap : discriminant a b c d *
        (dot (quarter (cutNormal a b c d)) L * dot (quarter (cutNormal a b c d)) L) <
      margin a b c d L u*margin a b c d L u) :
    dot (x-(a+b)) L<u := by
  let N := cutNormal a b c d
  let z := x-(a+b)
  let M := margin a b c d L u
  let W := dot z (quarter N)*dot (quarter N) L
  have E := dot_decomp z N L
  have Hl := cut_equation a b c d x ha hc
  change dot z N=cutHeight a b c d at Hl
  rw [Hl] at E
  have ID : norm N*(u-dot z L)=M-W := by
    unfold M margin W
    change _ = norm N*u-cutHeight a b c d*dot N L - dot z (quarter N)*dot (quarter N) L
    grind
  have GG : W*W<M*M := by
    have HH := transverse_square a b c d x ha hc
    change dot z (quarter N)*dot z (quarter N)=discriminant a b c d at HH
    change discriminant a b c d*(dot (quarter N) L*dot (quarter N) L)<M*M at hgap
    have Ew : W*W = (dot z (quarter N)*dot z (quarter N)) *
        (dot (quarter N) L*dot (quarter N) L) := by unfold W; grind
    rwa [Ew,HH]
  have MW : W<M := by
    by_cases hh : M≤W
    · have G := mul_nonneg (show 0≤W-M by grind) (show 0≤W+M by grind)
      grind
    · grind
  have Hpos : 0<norm N*(u-dot z L) := by rw [ID]; grind
  change dot z L<u
  by_cases hh : u≤dot z L
  · have B := mul_nonneg (show 0≤norm N from Std.le_of_lt hn) (show 0≤dot z L-u by grind)
    grind
  · grind

end A359009.DigonCutCertificate

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    unless env.isImportedConst name do
      if let .axiomInfo _ := info then throwError "unexpected custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
