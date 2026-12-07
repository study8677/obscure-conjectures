import Std

theorem weightedBitBound (a c t x : Int) (bit : Bool)
    (hb : x ≤ if bit then c else a) :
    x ≤ a + max 0 (c-a-t) + (if bit then t else 0) := by
  cases bit with
  | false => simp at hb ⊢; omega
  | true => simp at hb ⊢; omega

theorem omitSelf (v d t row req self : Int)
    (hLower : req ≤ v) (hUpper : v ≤ d*t + row - self) :
    req - d*t + self ≤ row := by omega

#print axioms weightedBitBound
#print axioms omitSelf
