import Lean
namespace NineByNine

theorem universalCount (m k : Nat) (large : m≥71)
    (capacity : m≤63+2*k) : k≥4 := by omega

theorem projectionGap :
    (List.range 11).all (fun j => let k:=j+4; 18*k-k*k>54) = true := by decide

theorem triangleGaps : 56+9*17+136<347 ∧ 56+9*21+210<459 := by decide

#print axioms universalCount
#print axioms projectionGap
#print axioms triangleGaps
end NineByNine
