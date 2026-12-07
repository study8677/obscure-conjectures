import Init.Omega
namespace StarTwentyArithmetic

def C2 (x : Nat) : Nat := x*(x-1)/2
def cliqueSlots (s a b : Nat) : Bool :=
  (List.range (s+1)).all (fun j => if j*(s+1-j)≤5*(s+1) then j≤a || b≤j else true)
def balanced (b total : Nat) : Nat :=
  let q := total/b
  let r := total%b
  (b-r)*C2 q+r*C2 (q+1)

theorem slots : cliqueSlots 22 7 16=true ∧ cliqueSlots 24 6 19=true := by decide
theorem sizes :
    (697+3*23)/2=383 ∧ (697+3*21)/2=380 ∧
    253+11*5+C2 11<383 ∧ 253+23+10*5+C2 11<383 ∧
    210+13*6+C2 13<380 ∧ 210+93+76<380 := by decide
theorem denseLocal :
    ([2,3,4,5] : List Nat).map (fun t =>
      let u:=13-t
      210+79+9*t+C2 u+u+C2 t)=[374,374,376,380] := by decide
theorem sets :
   balanced 17 24=7 ∧ C2 4<7 ∧ balanced 22 48=30 ∧ C2 8<30 ∧
   8*16<22*6 := by decide

#print axioms C2
#print axioms cliqueSlots
#print axioms balanced
#print axioms slots
#print axioms sizes
#print axioms denseLocal
#print axioms sets
end StarTwentyArithmetic
