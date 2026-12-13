import ReducedSquareBounds

namespace A359009.ReducedBoolBounds
open Lean.Grind Std FixedIntervalRecovery FixedPairReplay

noncomputable def minFast (a b : Int) : Int := bif Int.ble' a b then a else b
noncomputable def maxFast (a b : Int) : Int := bif Int.ble' a b then b else a
theorem minFast_eq (a b : Int) : minFast a b=min a b := by
  simp only [minFast,Bool.cond_eq_ite,Int.ble'_eq_true]
  by_cases H : a≤b
  · rw [ite_eq_left H,Int.min_eq_left H]
  · rw [ite_eq_right H,Int.min_eq_right (by omega)]
theorem maxFast_eq (a b : Int) : maxFast a b=max a b := by
  simp only [maxFast,Bool.cond_eq_ite,Int.ble'_eq_true]
  by_cases H : a≤b
  · rw [ite_eq_left H,Int.max_eq_right H]
  · rw [ite_eq_right H,Int.max_eq_left (by omega)]

noncomputable def mulFour (A B : Box) : Box :=
  let p := A.lo*B.lo
  let q := A.lo*B.hi
  let r := A.hi*B.lo
  let t := A.hi*B.hi
  ⟨minFast (minFast p q) (minFast r t),maxFast (maxFast p q) (maxFast r t)⟩
theorem mulFour_eq (A B : Box) : mulFour A B=RawPairInterval.rawMul A B := by
  simp only [mulFour,RawPairInterval.rawMul,minFast_eq,maxFast_eq]

noncomputable def mulFast (A B : Box) : Box :=
  bif Int.ble' 0 A.lo then
    bif Int.ble' 0 B.lo then ⟨A.lo*B.lo,A.hi*B.hi⟩
    else bif Int.ble' B.hi 0 then ⟨A.hi*B.lo,A.lo*B.hi⟩
    else ⟨A.hi*B.lo,A.hi*B.hi⟩
  else bif Int.ble' A.hi 0 then
    bif Int.ble' 0 B.lo then ⟨A.lo*B.hi,A.hi*B.lo⟩
    else bif Int.ble' B.hi 0 then ⟨A.hi*B.hi,A.lo*B.lo⟩
    else ⟨A.lo*B.hi,A.lo*B.lo⟩
  else
    bif Int.ble' 0 B.lo then ⟨A.lo*B.hi,A.hi*B.hi⟩
    else bif Int.ble' B.hi 0 then ⟨A.hi*B.lo,A.lo*B.lo⟩
    else mulFour A B
theorem mulFast_eq (A B : Box) : mulFast A B=RawSignedProduct.signedMul A B := by
  simp only [mulFast,Bool.cond_eq_ite,Int.ble'_eq_true,mulFour_eq,RawSignedProduct.signedMul]

noncomputable def squareBool (x : Box) : Box :=
  bif Int.ble' 0 x.lo then ⟨x.lo*x.lo,x.hi*x.hi⟩
  else bif Int.ble' x.hi 0 then ⟨x.hi*x.hi,x.lo*x.lo⟩
  else ⟨x.lo*x.hi,maxFast (x.lo*x.lo) (x.hi*x.hi)⟩
theorem squareBool_eq (x : Box) : squareBool x=ReducedSquareBounds.square x := by
  simp only [squareBool,ReducedSquareBounds.square,Bool.cond_eq_ite,Int.ble'_eq_true,maxFast_eq]

noncomputable def dotFast (a b : Vec) : Box := add (mulFast a.1 b.1) (mulFast a.2 b.2)
theorem dotFast_eq (a b : Vec) : dotFast a b=SignedPairInterval.rawDot a b := by
  simp only [dotFast,SignedPairInterval.rawDot,mulFast_eq]

noncomputable def normBool (a : Vec) : Box := add (squareBool a.1) (squareBool a.2)
theorem normBool_eq (a : Vec) : normBool a=ReducedSquareBounds.normFast a := by
  simp only [normBool,ReducedSquareBounds.normFast,squareBool_eq]

theorem ble'_decide (a b : Int) : Int.ble' a b=decide (a≤b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Int.ble'_eq_true,decide_eq_true_eq]

theorem blt'_decide (a b : Int) : Int.blt' a b=decide (a<b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Int.blt'_eq_true,decide_eq_true_eq]

end A359009.ReducedBoolBounds
