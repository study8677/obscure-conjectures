import Init.Omega

namespace SideTenArithmetic

def rows : List (Nat × Nat × Nat) :=
  (List.range 41).flatMap fun s =>
    ([0,1] : List Nat).flatMap fun p => (List.range 189).map fun n => (s,p,n)

def possible (x : Nat × Nat × Nat) : Bool :=
  let (s,p,n) := x
  let v := s+10
  let cap := s - ((s+p)%2)
  decide (27≤v ∧ n≤s*10 ∧ n%2=(s*p)%2 ∧ n%2=0 ∧
    1080*s*10+45*v*(188-n)≤7776*v ∧ n≤6*cap+4*(12+p))

set_option maxRecDepth 30000 in
theorem size_cases : rows.filter possible =
    [(24,0,186),(24,0,188),(24,1,186),(24,1,188),(25,0,188)] := by decide

theorem odd_case_caps : (5*23+5*13 : Nat)<188 ∧ (6*23+4*11 : Nat)<188 := by decide

theorem schur_global : (325-188)*7+6*400<576*7 := by decide

theorem complete_hubs : 60*11+6*144<144*11 := by decide

theorem hub_terms :
    ([0,1] : List Nat).all (fun c => decide (2*c*11+(12-c)^2≤144)) = true ∧
    ([0,1,2,3] : List Nat).all (fun c => decide (2*c*9+(12-c)^2≤144)) = true := by decide

theorem one_deficient_total : (60+16)*11+5*144<144*11 := by decide

#print axioms rows
#print axioms possible
#print axioms size_cases
#print axioms odd_case_caps
#print axioms schur_global
#print axioms complete_hubs
#print axioms hub_terms
#print axioms one_deficient_total
end SideTenArithmetic
