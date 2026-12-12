import SixRootSplit
import FixedRootTables

namespace EquilateralChord.ScaledTable
open Lean.Grind A401089
open PrimitivePolynomial PolynomialFrobenius RootCharacterSum CRTCharacter GramTensor GenericGram TreeReduction
open MonicRemainder FixedRootTables
attribute [local instance] Semiring.natCast Ring.intCast
variable {A : Type} [CommRing A]

def phi6 : List Int := [1,-1]

def smallPower (d j : Nat) : Int :=
  if d=6 then PentagonRadix.encode 128 (powers phi6 j) else packedPower false 3 j

def key6 : List Int := [1, 128, 127, -1, -128, -127]

def key30 : List Int := [1, 128, 16384, 2097152, 268435456, 34359738368, 4398046511104, 562949953421312, -562915323150465, 567347997818881, 34359738367, 4398046510976, 562949953404928, -562915325247617, 567347729383425, -1, -128, -16384, -2097152, -268435456, -34359738368, -4398046511104, -562949953421312, 562915323150465, -567347997818881, -34359738367, -4398046510976, -562949953404928, 562915325247617, -567347729383425]


def tableKey (d j : Nat) : Int := (if d=6 then key6 else key30).getD j 0

theorem key6_checked : ∀ j : Fin 6, tableKey 6 j.val=smallPower 6 j.val := by decide +kernel

theorem key30_checked : ∀ j : Fin 30, tableKey 30 j.val=smallPower 30 j.val := by decide +kernel

theorem key_agrees (d j : Nat) (hd : d=6 ∨ d=30) (hj : j<d) : tableKey d j=smallPower d j := by
  rcases hd with rfl|rfl
  · exact key6_checked ⟨j,hj⟩
  · exact key30_checked ⟨j,hj⟩

def indices (d : Nat) (x : Int) : List Nat :=
  [((x/2)%(d:Int)).toNat, (((d:Int)/2-(x+1)/2)%(d:Int)).toNat]

def tripleIndices (d : Nat) (x y z : Int) : List Nat :=
  indices d x++indices d y++indices d z

def packedAt (d : Nat) (x : Int) : Int :=
  tableKey d (((x/2)%(d:Int)).toNat)+tableKey d ((((d:Int)/2-(x+1)/2)%(d:Int)).toNat)

def domain (d : Nat) (x y z : Int) : Prop :=
  -(d:Int)/2<x ∧ x≤y ∧ y≤z ∧ z<(d:Int)/2 ∧ x%2=y%2 ∧ x%2=z%2 ∧
  -(d:Int)/3≤x+y ∧ y+z≤(d:Int)/3 ∧ z-x≤2*(d:Int)/3

def known (d : Nat) (x y z : Int) : Prop :=
  (y=0 ∧ x+z=0) ∨ (z-x=2*(d:Int)/3 ∧ y= -(d:Int)/3-x) ∨
  (d=30 ∧ ((x=-9 ∧ y=3 ∧ z=5) ∨ (x=-5 ∧ y=-3 ∧ z=9)))

instance (d : Nat) (x y z : Int) : Decidable (domain d x y z) := by unfold domain; infer_instance
instance (d : Nat) (x y z : Int) : Decidable (known d x y z) := by unfold known; infer_instance

def tableCheck (d : Nat) : Bool :=
  let vals := (List.range (d-1)).map (fun i : Nat => (i:Int)+1-(d:Int)/2)
  vals.all (fun x=>vals.all (fun y=>vals.all (fun z=>if domain d x y z then
    ((packedAt d x+packedAt d y+packedAt d z==0)==decide (known d x y z)) else true)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem table6_check : tableCheck 6=true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem table30_check : tableCheck 30=true := by decide +kernel

theorem table_classifies (d : Nat) (hd : d=6 ∨ d=30) (x y z : Int) (h : domain d x y z) :
    packedAt d x+packedAt d y+packedAt d z=0 ↔ known d x y z := by
  have hP : (0:Int)<d := by rcases hd with rfl|rfl <;> decide
  have hdEven : (d:Int)%2=0 := by rcases hd with rfl|rfl <;> decide
  let vals := (List.range (d-1)).map (fun i : Nat => (i:Int)+1-(d:Int)/2)
  have mem (t : Int) (ht : -(d:Int)/2<t) (ht' : t<(d:Int)/2) : t∈vals := by
    let j := (t-1+(d:Int)/2).toNat
    have eq : (j:Int)=t-1+(d:Int)/2 := by dsimp [j]; omega
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),by omega⟩
  have hx := mem x h.1 (by have h1:=h.2.1; have h2:=h.2.2.1; have h3:=h.2.2.2.1; omega)
  have hy := mem y (by have h1:=h.1; have h2:=h.2.1; omega)
    (by have h1:=h.2.2.1; have h2:=h.2.2.2.1; omega)
  have hz := mem z (by have h1:=h.1; have h2:=h.2.1; have h3:=h.2.2.1; omega) h.2.2.2.1
  have v : tableCheck d=true := by rcases hd with rfl|rfl; exact table6_check; exact table30_check
  unfold tableCheck at v
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp v x hx) y hy) z hz
  simp only [h,ite_true,beq_iff_eq] at e
  simpa only [beq_iff_eq,decide_eq_true_eq] using (Bool.eq_iff_iff.mp e)

end EquilateralChord.ScaledTable
