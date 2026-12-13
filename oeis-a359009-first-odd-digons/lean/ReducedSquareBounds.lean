import SignedPairInterval

namespace A359009.ReducedSquareBounds
open Lean.Grind Std FixedIntervalRecovery FixedPairReplay

def square (x : Box) : Box :=
  if 0≤x.lo then ⟨x.lo*x.lo,x.hi*x.hi⟩
  else if x.hi≤0 then ⟨x.hi*x.hi,x.lo*x.lo⟩
  else ⟨x.lo*x.hi,max (x.lo*x.lo) (x.hi*x.hi)⟩

theorem square_eq (x : Box) : square x=RawSignedProduct.signedMul x x := by
  obtain ⟨l,h⟩ := x
  by_cases L : 0≤l
  · simp [square,RawSignedProduct.signedMul,L]
  · by_cases H : h≤0
    · simp [square,RawSignedProduct.signedMul,L,H]
    · have l0 : l≤0 := by omega
      have h0 : 0≤h := by omega
      have ll : 0≤l*l := Int.mul_nonneg_of_nonpos_of_nonpos l0 l0
      have hh : 0≤h*h := Int.mul_nonneg h0 h0
      have lh : l*h≤0 := Int.mul_nonpos_of_nonpos_of_nonneg l0 h0
      have E : h*l=l*h := Int.mul_comm _ _
      simp only [square,RawSignedProduct.signedMul,RawPairInterval.rawMul,L,H,ite_false,
        E,Int.min_eq_right (Std.le_trans lh ll),Int.min_eq_left (Std.le_trans lh hh),
        Int.min_self,Int.max_eq_left (Std.le_trans lh ll),Int.max_eq_right (Std.le_trans lh hh)]

def normFast (a : Vec) : Box := add (square a.1) (square a.2)
theorem normFast_eq (a : Vec) : normFast a=SignedPairInterval.rawDot a a := by
  simp only [normFast,SignedPairInterval.rawDot,square_eq]

end A359009.ReducedSquareBounds
