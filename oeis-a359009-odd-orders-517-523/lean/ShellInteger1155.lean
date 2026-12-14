import IntCapSound

namespace Recovery1155
open IntCap Lean.Grind Lean.Grind.OrderedRing
attribute [local instance] Ring.intCast

structure ShellBoxes where
  scale : Int
  P : I
  Q : I
  r : I
  R : I
  cosj : I
  cos3 : I

def iscale (k : Int) (x : I) : I := (⟨k,k⟩ : I).mul x
def ShellBoxes.D (w : ShellBoxes) : I :=
  (iscale w.scale (w.P.sq.add w.Q.sq)).sub (iscale 2 (w.P.mul (w.Q.mul w.cosj)))
def ShellBoxes.low (w : ShellBoxes) : I := iscale w.scale ((w.R.sub w.r).sq)
def ShellBoxes.high (w : ShellBoxes) : I := iscale w.scale ((w.R.add w.r).sq)
def ShellBoxes.gap (w : ShellBoxes) : I :=
  (iscale 2 (w.D.mul (w.r.sq.mul ((⟨w.scale,w.scale⟩ : I).add w.cos3)))).sub
    ((w.D.add (iscale w.scale (w.r.sq.sub w.R.sq))).sq)

section
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

theorem iscale_sound (k : Int) {x : I} {t : F} (h : Contains x t) :
    Contains (iscale k x) ((k:F)*t) :=
  I.mul_sound (show Contains ⟨k,k⟩ (k:F) from ⟨Std.le_refl _,Std.le_refl _⟩) h

theorem shell_dist_sound (w : ShellBoxes) {p q j : F}
    (bp : Contains w.P ((w.scale:F)*p)) (bq : Contains w.Q ((w.scale:F)*q))
    (bj : Contains w.cosj ((w.scale:F)*j)) :
    let h := (w.scale:F)
    Contains w.D (h*h*h*(p*p+q*q-2*p*q*j)) := by
  have C := I.sub_sound (iscale_sound w.scale (I.add_sound (I.sq_sound bp) (I.sq_sound bq)))
    (iscale_sound 2 (I.mul_sound bp (I.mul_sound bq bj)))
  change Contains w.D _ at C
  have e : (w.scale:F)*(((w.scale:F)*p)*((w.scale:F)*p)+((w.scale:F)*q)*((w.scale:F)*q))-
      ((2:Int):F)*(((w.scale:F)*p)*(((w.scale:F)*q)*((w.scale:F)*j))) =
      ((w.scale:F)*(w.scale:F)*(w.scale:F))*(p*p+q*q-2*p*q*j) := by
    rw [Ring.intCast_ofNat]
    grind only
  rwa [e] at C

theorem shell_gap_sound (w : ShellBoxes) {d r R c : F}
    (bd : Contains w.D ((w.scale:F)*(w.scale:F)*(w.scale:F)*d))
    (br : Contains w.r ((w.scale:F)*r)) (bR : Contains w.R ((w.scale:F)*R))
    (bc : Contains w.cos3 ((w.scale:F)*c)) :
    let h := (w.scale:F)
    Contains w.gap (h*h*h*(h*h*h)*(2*d*(r*r)*(1+c)-(d+r*r-R*R)*(d+r*r-R*R))) := by
  let h := (w.scale:F)
  have bc' : Contains ((⟨w.scale,w.scale⟩ : I).add w.cos3) (h+h*c) :=
    I.add_sound ⟨Std.le_refl _,Std.le_refl _⟩ bc
  have C := I.sub_sound (iscale_sound 2 (I.mul_sound bd (I.mul_sound (I.sq_sound br) bc')))
    (I.sq_sound (I.add_sound bd (iscale_sound w.scale (I.sub_sound (I.sq_sound br) (I.sq_sound bR)))))
  change Contains w.gap _ at C
  have e : ((2:Int):F)*(h*h*h*d*((h*r)*(h*r)*(h+h*c)))-
      (h*h*h*d+h*((h*r)*(h*r)-(h*R)*(h*R)))*(h*h*h*d+h*((h*r)*(h*r)-(h*R)*(h*R))) =
      h*h*h*(h*h*h)*(2*d*(r*r)*(1+c)-(d+r*r-R*R)*(d+r*r-R*R)) := by
    rw [Ring.intCast_ofNat]
    grind only
  change Contains w.gap (h*h*h*(h*h*h)*(2*d*(r*r)*(1+c)-(d+r*r-R*R)*(d+r*r-R*R)))
  rw [←e]
  exact C
end

#print axioms shell_dist_sound
#print axioms shell_gap_sound
end Recovery1155
