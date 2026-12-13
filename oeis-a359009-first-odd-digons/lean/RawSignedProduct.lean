import RawPairInterval

namespace A359009.RawSignedProduct
open Lean.Grind Std OrderedRing
attribute [local instance] Ring.intCast
open FixedIntervalRecovery

def signedMul (A B : Box) : Box :=
  if 0≤A.lo then
    if 0≤B.lo then ⟨A.lo*B.lo,A.hi*B.hi⟩
    else if B.hi≤0 then ⟨A.hi*B.lo,A.lo*B.hi⟩
    else ⟨A.hi*B.lo,A.hi*B.hi⟩
  else if A.hi≤0 then
    if 0≤B.lo then ⟨A.lo*B.hi,A.hi*B.lo⟩
    else if B.hi≤0 then ⟨A.hi*B.hi,A.lo*B.lo⟩
    else ⟨A.lo*B.hi,A.lo*B.lo⟩
  else
    if 0≤B.lo then ⟨A.lo*B.hi,A.hi*B.hi⟩
    else if B.hi≤0 then ⟨A.hi*B.lo,A.lo*B.lo⟩
    else RawPairInterval.rawMul A B

theorem signed_eq_raw (A B : Box) (L : A.lo≤A.hi) (M : B.lo≤B.hi) :
    signedMul A B=RawPairInterval.rawMul A B := by
  obtain ⟨a,b⟩ := A
  obtain ⟨c,d⟩ := B
  change a≤b at L
  change c≤d at M
  have LaP (Q : 0≤a) := Int.mul_le_mul_of_nonneg_left M Q
  have LbP (Q : 0≤b) := Int.mul_le_mul_of_nonneg_left M Q
  have LcP (Q : 0≤c) := Int.mul_le_mul_of_nonneg_right L Q
  have LdP (Q : 0≤d) := Int.mul_le_mul_of_nonneg_right L Q
  have LaN (Q : a≤0) := Int.mul_le_mul_of_nonpos_left Q M
  have LbN (Q : b≤0) := Int.mul_le_mul_of_nonpos_left Q M
  have LcN (Q : c≤0) := Int.mul_le_mul_of_nonpos_right L Q
  have LdN (Q : d≤0) := Int.mul_le_mul_of_nonpos_right L Q
  unfold signedMul
  dsimp only
  split <;> rename_i H
  · have BP : 0≤b := by omega
    split <;> rename_i I
    · have DP : 0≤d := by omega
      unfold RawPairInterval.rawMul
      dsimp only
      rw [Int.min_eq_left (LaP H),Int.min_eq_left (LbP BP),Int.min_eq_left (LcP I),
        Int.max_eq_right (LaP H),Int.max_eq_right (LbP BP),Int.max_eq_right (LdP DP)]
    · split <;> rename_i J
      · have CN : c≤0 := by omega
        unfold RawPairInterval.rawMul
        dsimp only
        rw [Int.min_eq_left (LaP H),Int.min_eq_left (LbP BP),Int.min_eq_right (LcN CN),
          Int.max_eq_right (LaP H),Int.max_eq_right (LbP BP),Int.max_eq_left (LdN J)]
      · have CN : c≤0 := by omega
        have DP : 0≤d := by omega
        unfold RawPairInterval.rawMul
        dsimp only
        rw [Int.min_eq_left (LaP H),Int.min_eq_left (LbP BP),Int.min_eq_right (LcN CN),
          Int.max_eq_right (LaP H),Int.max_eq_right (LbP BP),Int.max_eq_right (LdP DP)]
  · have AN : a≤0 := by omega
    split <;> rename_i I
    · split <;> rename_i J
      · have DP : 0≤d := by omega
        unfold RawPairInterval.rawMul
        dsimp only
        rw [Int.min_eq_right (LaN AN),Int.min_eq_right (LbN I),Int.min_eq_left (LdP DP),
          Int.max_eq_left (LaN AN),Int.max_eq_left (LbN I),Int.max_eq_right (LcP J)]
      · split <;> rename_i K
        · have CN : c≤0 := by omega
          unfold RawPairInterval.rawMul
          dsimp only
          rw [Int.min_eq_right (LaN AN),Int.min_eq_right (LbN I),Int.min_eq_right (LdN K),
            Int.max_eq_left (LaN AN),Int.max_eq_left (LbN I),Int.max_eq_left (LcN CN)]
        · have CN : c≤0 := by omega
          have DP : 0≤d := by omega
          unfold RawPairInterval.rawMul
          dsimp only
          rw [Int.min_eq_right (LaN AN),Int.min_eq_right (LbN I),Int.min_eq_left (LdP DP),
            Int.max_eq_left (LaN AN),Int.max_eq_left (LbN I),Int.max_eq_left (LcN CN)]
    · have BP : 0≤b := by omega
      split <;> rename_i J
      · have AL : a*d≤b*c := Std.le_trans (Int.mul_nonpos_of_nonpos_of_nonneg AN (by omega)) (Int.mul_nonneg BP J)
        have BL : a*c≤b*d := Std.le_trans (Int.mul_nonpos_of_nonpos_of_nonneg AN J) (Int.mul_nonneg BP (by omega))
        unfold RawPairInterval.rawMul
        dsimp only
        rw [Int.min_eq_right (LaN AN),Int.min_eq_left (LbP BP),Int.min_eq_left AL,
          Int.max_eq_left (LaN AN),Int.max_eq_right (LbP BP),Int.max_eq_right BL]
      · split <;> rename_i K
        · have AL : b*c≤a*d := Std.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos BP (by omega)) (Int.mul_nonneg_of_nonpos_of_nonpos AN K)
          have BL : b*d≤a*c := Std.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos BP K) (Int.mul_nonneg_of_nonpos_of_nonpos AN (by omega))
          unfold RawPairInterval.rawMul
          dsimp only
          rw [Int.min_eq_right (LaN AN),Int.min_eq_left (LbP BP),Int.min_eq_right AL,
            Int.max_eq_left (LaN AN),Int.max_eq_right (LbP BP),Int.max_eq_left BL]
        · rfl

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem signed_sound (s t : Int) {A B : Box} {x y : R} (X : Holds s A x) (Y : Holds t B y) :
    Holds (s*t) (signedMul A B) (x*y) := by
  have LA : A.lo≤A.hi := le_of_intCast_le_intCast _ _ (Std.le_trans X.1 X.2)
  have LB : B.lo≤B.hi := le_of_intCast_le_intCast _ _ (Std.le_trans Y.1 Y.2)
  rw [signed_eq_raw A B LA LB]
  exact RawPairInterval.mul_sound s t X Y

end A359009.RawSignedProduct
