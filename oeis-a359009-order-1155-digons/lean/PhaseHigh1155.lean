import N1155RootEnclosures
import ShellInteger1155

namespace Recovery1155
open IntCap Lean.Grind Lean.Grind.OrderedRing
open N1155 (highTable seedScale seedBox rootHighFromSeed)
attribute [local instance] Ring.intCast
set_option maxRecDepth 1000000
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]

def phaseHighIx (j : Nat) := (578*j)%1155

def phaseHighBox (j : Nat) : V :=
  let q := highTable (phaseHighIx j)
  if j%2=0 then q else ⟨q.x.neg,q.y.neg⟩

def phaseValue (a : Point F) (j : Nat) : Point F :=
  let w := a.cpow (phaseHighIx j)
  if j%2=0 then w else ⟨-w.x,-w.y⟩

theorem phaseHighBox_sound (a : Point F) (ha : Covers seedBox (a.scalePow (seedScale:F))) (j : Nat) :
    Covers (phaseHighBox j) ((phaseValue a j).scalePow (seedScale:F)) := by
  unfold phaseHighBox phaseValue
  dsimp only
  have N : phaseHighIx j≤1155 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
  have Q := rootHighFromSeed a ha _ N
  split
  · exact Q
  ·
    have X := I.neg_sound Q.1
    have Y := I.neg_sound Q.2
    have y1 : (seedScale:F)*(-(a.cpow (phaseHighIx j)).x)= -((a.cpow (phaseHighIx j)).scalePow (seedScale:F)).x := by
      simp only [Point.scalePow]
      grind only
    have y2 : (seedScale:F)*(-(a.cpow (phaseHighIx j)).y)= -((a.cpow (phaseHighIx j)).scalePow (seedScale:F)).y := by
      simp only [Point.scalePow]
      grind only
    constructor
    · change Contains _ ((seedScale:F)*(-(a.cpow (phaseHighIx j)).x))
      rwa [y1]
    · change Contains _ ((seedScale:F)*(-(a.cpow (phaseHighIx j)).y))
      rwa [y2]

def shellBoxesOf (d e j : Nat) : ShellBoxes :=
  ⟨seedScale,iscale 2 (phaseHighBox d).x,iscale 2 (phaseHighBox e).x,
    iscale 2 (phaseHighBox d).y,iscale 2 (phaseHighBox e).y,(phaseHighBox j).x,(phaseHighBox 3).x⟩

theorem shellBoxesDist1155_sound (a : Point F) (ha : Covers seedBox (a.scalePow (seedScale:F))) (d e j : Nat) :
    let p := 2*(phaseValue a d).x
    let q := 2*(phaseValue a e).x
    let jv := (phaseValue a j).x
    let h := (seedScale:F)
    Contains (shellBoxesOf d e j).D (h*h*h*(p*p+q*q-2*p*q*jv)) := by
  let p := 2*(phaseValue a d).x
  let q := 2*(phaseValue a e).x
  let jv := (phaseValue a j).x
  let h := (seedScale:F)
  have xd := (phaseHighBox_sound a ha d).1
  have xe := (phaseHighBox_sound a ha e).1
  have xj := (phaseHighBox_sound a ha j).1
  have hp : Contains (iscale 2 (phaseHighBox d).x) (h*p) := by
    have X := iscale_sound 2 xd
    change Contains _ (((2:Int):F)*(h*(phaseValue a d).x)) at X
    rw [Ring.intCast_ofNat] at X
    have H : (2:F)*(h*(phaseValue a d).x)=h*p := by dsimp [p];grind only
    rwa [H] at X
  have hq : Contains (iscale 2 (phaseHighBox e).x) (h*q) := by
    have X := iscale_sound 2 xe
    change Contains _ (((2:Int):F)*(h*(phaseValue a e).x)) at X
    rw [Ring.intCast_ofNat] at X
    have H : (2:F)*(h*(phaseValue a e).x)=h*q := by dsimp [q];grind only
    rwa [H] at X
  exact shell_dist_sound (shellBoxesOf d e j) hp hq xj

#print axioms phaseHighBox_sound
#print axioms shellBoxesDist1155_sound
end Recovery1155
