import Std

namespace StarIncidence

/-- The five sorted patterns left by the degree and order conditions. -/
theorem profiles (a b c d : Nat)
    (ha : a = 15 ∨ a = 17 ∨ a = 19 ∨ a = 21 ∨ a = 23)
    (hb : b = 15 ∨ b = 17 ∨ b = 19 ∨ b = 21 ∨ b = 23)
    (hc : c = 15 ∨ c = 17 ∨ c = 19 ∨ c = 21 ∨ c = 23)
    (hd : d = 15 ∨ d = 17 ∨ d = 19 ∨ d = 21 ∨ d = 23)
    (hs : a ≤ b ∧ b ≤ c ∧ c ≤ d)
    (ht : a+b+c+d = 84) :
    (a,b,c,d) = (15,23,23,23) ∨
    (a,b,c,d) = (17,21,23,23) ∨
    (a,b,c,d) = (19,19,23,23) ∨
    (a,b,c,d) = (19,21,21,23) ∨
    (a,b,c,d) = (21,21,21,21) := by
  rcases ha with ha | ha | ha | ha | ha <;>
    rcases hb with hb | hb | hb | hb | hb <;>
    rcases hc with hc | hc | hc | hc | hc <;>
    rcases hd with hd | hd | hd | hd | hd <;>
    subst a <;> subst b <;> subst c <;> subst d <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr (Or.inl rfl)) |
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) |
      exact Or.inr (Or.inr (Or.inr (Or.inr rfl))) | omega

theorem square_bound (a : Nat) (h : a ≤ 3) : a*a ≤ 3*a := by
  have h' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases h' with h' | h' | h' | h' <;> subst a <;> decide

/-- Integer-scaled light projections with denominators at least 16. -/
theorem at_most_three_light (a b c d : Nat)
    (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3) (hd : d ≤ 3)
    (hn : 16*(a+b+c+d) ≤ 48+(a*a+b*b+c*c+d*d)) : a+b+c+d ≤ 3 := by
  have A := square_bound a ha
  have B := square_bound b hb
  have C := square_bound c hc
  have D := square_bound d hd
  omega

/-- Numerator and denominator before taking the sum. -/
def dn (w : Nat) : Int := (w : Int)-3
def num (w : Nat) : Int :=
  (w : Int)*(51-(w : Int))*dn w - (w : Int)*((w : Int)-1)*(40-(w : Int))

theorem weighted_lower (a b c d : Nat)
    (ha : a = 15 ∨ a = 17 ∨ a = 19 ∨ a = 21 ∨ a = 23)
    (hb : b = 15 ∨ b = 17 ∨ b = 19 ∨ b = 21 ∨ b = 23)
    (hc : c = 15 ∨ c = 17 ∨ c = 19 ∨ c = 21 ∨ c = 23)
    (hd : d = 15 ∨ d = 17 ∨ d = 19 ∨ d = 21 ∨ d = 23)
    (hs : a ≤ b ∧ b ≤ c ∧ c ≤ d)
    (ht : a+b+c+d = 84) :
    708 * dn a * dn b * dn c * dn d <
    num a * dn b * dn c * dn d +
    dn a * num b * dn c * dn d +
    dn a * dn b * num c * dn d +
    dn a * dn b * dn c * num d := by
  have hh := profiles a b c d ha hb hc hd hs ht
  rcases hh with h | h | h | h | h <;>
    injection h with ha0 hd0 <;> injection hd0 with hb0 hd1 <;>
    injection hd1 with hc0 hd2 <;> subst a <;> subst b <;>
    subst c <;> subst d <;> simp only [dn,num] <;> decide

#print axioms StarIncidence.weighted_lower
#print axioms StarIncidence.at_most_three_light
end StarIncidence
