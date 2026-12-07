import Lean
namespace NineByNineStrong
theorem unsignedExcess :
    (List.range 11).all (fun j => let k:=j+4; 18*k-k*k>54) = true ∧
    18*15-64>54 ∧ 18*16-64>54 := by decide

theorem signedReduction :
    (List.range 19).all (fun n => 18*n-n*n>54 || min n (18-n)≤3) = true := by decide

theorem triangleGaps :
    56+9*17+136<347 ∧ 56+9*21+210<459 := by decide

#print axioms unsignedExcess
#print axioms signedReduction
#print axioms triangleGaps
end NineByNineStrong
