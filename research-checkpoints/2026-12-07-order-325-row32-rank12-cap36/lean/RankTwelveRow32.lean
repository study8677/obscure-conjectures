import Lean
namespace RankTwelveRow32

theorem terminal (q e l d f : Nat) (total : e+q=38)
    (split :
      (l=1 ∧ d=3 ∧ 3≤f ∧ q≤16 ∧ e≤24) ∨
      (l=2 ∧ 2≤d ∧ 3≤f ∧ q≤12 ∧ e≤26))
    (fCap : f≤8) (edgeCap : e+d≤28)
    (crossCap : q+7*l+(4-l)*f≤32)
    (newCap : q≤2*(8-f)+2*(28-e-d)) :
    e=22 ∧ q=16 ∧ l=1 ∧ d=3 ∧ f=3 := by
  rcases split with ⟨rfl,rfl,_,_,_⟩ | ⟨rfl,_,_,_,_⟩ <;>
    simp at crossCap ⊢ <;> omega

theorem triangleGap : 100 + (72+34+5) + (45-3) < (488+22)/2 := by decide

#print axioms terminal
#print axioms triangleGap
end RankTwelveRow32
