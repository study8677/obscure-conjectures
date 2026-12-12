import EvenChordCube
import ScaleResidue

namespace EquilateralChord.ScaleAdmissible
open Lean.Grind ScaledTable ScaleResidue

def scaled (q p a : Int) : Int := 2*(a/q)+p

def RawFamilies (k x y z : Int) : Prop :=
  (y=0 ∧ x+z=0) ∨
  (z-x=4*k ∧ y= -2*k-x) ∨
  (k%5=0 ∧
    ((x= -9*(k/5) ∧ y=3*(k/5) ∧ z=5*(k/5)) ∨
      (x= -5*(k/5) ∧ y= -3*(k/5) ∧ z=9*(k/5))))

theorem scaled_admissible (k q : Int) (d : Nat) (hd : d=6 ∨ d=30)
    (hq : 0<q) (hM : q*(d:Int)=12*k)
    (x y z r p : Int) (h : ValidOffsets k (x,y,z)) (hxy : x≤y) (hyz : y≤z)
    (rp : 2*r=q*p) (hx : x%q=r) (hy : y%q=r) (hz : z%q=r) :
    domain d (scaled q p x) (scaled q p y) (scaled q p z) := by
  have X := residue_scaling q x r p hq rp hx
  have Y := residue_scaling q y r p hq rp hy
  have Z := residue_scaling q z r p hq rp hz
  change q*scaled q p x=2*x at X
  change q*scaled q p y=2*y at Y
  change q*scaled q p z=2*z at Z
  have qhalf : q*((d:Int)/2)=6*k := by rcases hd with rfl|rfl <;> omega
  have qthird : q*((d:Int)/3)=4*k := by rcases hd with rfl|rfl <;> omega
  have qtwoThird : q*(2*(d:Int)/3)=8*k := by rcases hd with rfl|rfl <;> omega
  simp only [ValidOffsets] at h
  unfold domain
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply (Int.mul_lt_mul_left hq).mp
    have e : q*(-(d:Int)/2) = -q*((d:Int)/2) := by
      have z : -(d:Int)/2= -((d:Int)/2) := by rcases hd with rfl|rfl <;> decide
      rw [z]
      grind
    rw [e,X,show -q*((d:Int)/2)= -(q*((d:Int)/2)) by grind,qhalf]
    omega
  · apply (Int.mul_le_mul_left hq).mp
    rw [X,Y]
    omega
  · apply (Int.mul_le_mul_left hq).mp
    rw [Y,Z]
    omega
  · apply (Int.mul_lt_mul_left hq).mp
    rw [Z,qhalf]
    omega
  · unfold scaled
    omega
  · unfold scaled
    omega
  · apply (Int.mul_le_mul_left hq).mp
    have e : -(d:Int)/3= -((d:Int)/3) := by rcases hd with rfl|rfl <;> decide
    rw [e,Int.mul_neg,qthird,Int.mul_add,X,Y]
    omega
  · apply (Int.mul_le_mul_left hq).mp
    rw [Int.mul_add,Y,Z,qthird]
    omega
  · apply (Int.mul_le_mul_left hq).mp
    rw [Int.mul_sub,Z,X,qtwoThird]
    omega

theorem scaled_known_lifts (k q : Int) (d : Nat) (hd : d=6 ∨ d=30)
    (hq : 0<q) (hM : q*(d:Int)=12*k)
    (x y z r p : Int) (rp : 2*r=q*p) (hx : x%q=r) (hy : y%q=r) (hz : z%q=r)
    (h : known d (scaled q p x) (scaled q p y) (scaled q p z)) :
    RawFamilies k x y z := by
  have X := residue_scaling q x r p hq rp hx
  have Y := residue_scaling q y r p hq rp hy
  have Z := residue_scaling q z r p hq rp hz
  change q*scaled q p x=2*x at X
  change q*scaled q p y=2*y at Y
  change q*scaled q p z=2*z at Z
  have qthird : q*((d:Int)/3)=4*k := by rcases hd with rfl|rfl <;> omega
  have qtwoThird : q*(2*(d:Int)/3)=8*k := by rcases hd with rfl|rfl <;> omega
  rcases h with ⟨z0,s0⟩|⟨a,b⟩|⟨rfl,e⟩
  · have XZ := congrArg (q*·) s0
    rw [Int.mul_add,X,Z,Int.mul_zero] at XZ
    rw [z0,Int.mul_zero] at Y
    exact Or.inl ⟨by omega,by omega⟩
  · have a' := congrArg (q*·) a
    rw [Int.mul_sub,Z,X,qtwoThird] at a'
    have b' := congrArg (q*·) b
    have E : -(d:Int)/3= -((d:Int)/3) := by rcases hd with rfl|rfl <;> decide
    rw [E,Int.mul_sub,Int.mul_neg,qthird,X,Y] at b'
    exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · have ep : q=2*(k/5) ∧ k%5=0 := by omega
    rcases e with ⟨a,b,c⟩|⟨a,b,c⟩
    · rw [a,ep.1] at X
      rw [b,ep.1] at Y
      rw [c,ep.1] at Z
      exact Or.inr (Or.inr ⟨ep.2,Or.inl ⟨by omega,by omega,by omega⟩⟩)
    · rw [a,ep.1] at X
      rw [b,ep.1] at Y
      rw [c,ep.1] at Z
      exact Or.inr (Or.inr ⟨ep.2,Or.inr ⟨by omega,by omega,by omega⟩⟩)

end EquilateralChord.ScaleAdmissible
