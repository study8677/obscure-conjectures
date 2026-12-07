import Init.Omega
namespace ConnectorEighteenArithmetic

theorem dots :
    (List.range 15).filter (fun c => 27≤3*c && 3*c≤29)=[9] ∧
    (List.range 15).filter (fun c => 30≤3*c && 3*c≤32)=[10] := by decide
theorem localBounds : 220<15^2 ∧ 2*21<8^2 ∧
    345+6*11<2*206 ∧ 14*3/7=6 := by decide
theorem globalBounds : 220/16=13 ∧ 14*13<17*12 := by decide

#print axioms dots
#print axioms localBounds
#print axioms globalBounds
end ConnectorEighteenArithmetic
