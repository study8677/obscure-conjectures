import CapSquareRoot

namespace A359009.CapIntervalConnected
open Lean.Grind Std A401089 RationalCauchy CirclePolynomials
open OrderedRing Field.IsOrdered CapSquareRoot

def Close {R : Type} [Field R] [LT R] (d x : R) : Prop := -d<x∧x<d
def Unit (x : Completion) : Prop := 0≤x∧x≤1
def Open01 (U : Completion→Prop) : Prop :=
  ∀ x : Completion,Unit x→U x→∃ ε : Completion,0<ε∧
    ∀ y : Completion,Unit y→Close ε (y-x)→U y

noncomputable def tag (U : Completion→Prop) (q : Rat) : Rat := by
  classical
  exact if U (const q) then -1 else 1

theorem tag_left (U : Completion→Prop) (q : Rat) (H : tag U q≤0) : U (const q) := by
  unfold tag at H
  split at H <;> grind

theorem tag_right (U : Completion→Prop) (q : Rat) (H : 0≤tag U q) : ¬U (const q) := by
  unfold tag at H
  split at H <;> grind

theorem interval01_connected (U V : Completion→Prop) (OU : Open01 U) (OV : Open01 V)
    (cover : ∀ x : Completion,Unit x→U x∨V x)
    (disj : ∀ x : Completion,Unit x→U x→V x→False)
    (u0 : U 0) (v1 : V 1) : False := by
  classical
  have nU1 : ¬U 1 := fun H=>disj 1 ⟨by grind,Std.le_refl _⟩ H v1
  let b : Bracket (tag U) :=
    ⟨0,1,by decide,
      by unfold tag; have E : U (const 0) := u0; rw [ite_eq_left E]; decide,
      by unfold tag; have E : ¬U (const 1) := nU1; rw [ite_eq_right E]; decide⟩
  let p := leftRep b
  let z := classOf p
  have I (n : Nat) : const (bisectN b n).lo≤z ∧ z≤const (bisectN b n).hi := by
    unfold z
    rw [←shift_eq p n]
    constructor
    · apply const_le_class_of_pointwise
      intro j
      exact (bisectN_nested b (show n≤j+n by omega)).1
    · apply class_le_const_of_pointwise
      intro j
      exact Std.le_trans (bisectN b (j+n)).sorted (bisectN_nested b (show n≤j+n by omega)).2
  have Z : Unit z := I 0
  have endpoints (n : Nat) :
      Unit (const (bisectN b n).lo)∧Unit (const (bisectN b n).hi) := by
    have A := bisectN_nested b (Nat.zero_le n)
    have B := (bisectN b n).sorted
    exact ⟨⟨const_le_of_rat_le _ _ A.1,const_le_of_rat_le _ _ (Std.le_trans B A.2)⟩,
      ⟨const_le_of_rat_le _ _ (Std.le_trans A.1 B),const_le_of_rat_le _ _ A.2⟩⟩
  have limits (ε : Completion) (E : 0<ε) :
      ∃ n : Nat,Close ε (const (bisectN b n).lo-z)∧Close ε (const (bisectN b n).hi-z) := by
    obtain ⟨q,q0,Q⟩ := const_gap ε E
    obtain ⟨n,F⟩ := bisectN_width_small b (q/2) (by grind)
    have D := (F n (Nat.le_refl _)).2
    have L : (bisectN b n).hi-(bisectN b n).lo<q := by grind
    have W := const_lt_of_rat_lt _ _ L
    rw [const_sub] at W
    have Z' := I n
    exact ⟨n,⟨by grind,by grind⟩,⟨by grind,by grind⟩⟩
  rcases cover z Z with A|B
  · obtain ⟨ε,e,F⟩ := OU z Z A
    obtain ⟨n,_,G⟩ := limits ε e
    exact (tag_right U _ (bisectN b n).hi_sign) (F _ (endpoints n).2 G)
  · obtain ⟨ε,e,F⟩ := OV z Z B
    obtain ⟨n,G,_⟩ := limits ε e
    exact disj _ (endpoints n).1 (tag_left U _ (bisectN b n).lo_sign) (F _ (endpoints n).1 G)

end A359009.CapIntervalConnected
