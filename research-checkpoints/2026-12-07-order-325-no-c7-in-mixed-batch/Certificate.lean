import Std

theorem labelCap (n e h : Int) (hn : n ≤ 8)
    (he : 0 ≤ e) (hs : 8*n-n*n ≥ 8*e) (hh : 28 ≤ h)
    (hu : h ≤ 64-7*n+2*e) : n ≤ 5 := by
  by_cases H : n ≤ 5
  · exact H
  · exfalso
    have sizes : n = 6 ∨ n = 7 ∨ n = 8 := by omega
    rcases sizes with nk | nk | nk
    · subst n; omega
    · subst n; omega
    · subst n; omega

theorem oneSource (a b : Nat) (ha : 6 ≤ a) (hb : 6 ≤ b) : 10 < a+b := by omega

theorem remaining : (53 : Nat)-7-3=43 := by decide

theorem ownerBudget (m : Nat) (h : 3*m ≤ 21) : m ≤ 7 := by omega

theorem starBudgets : (10 : Nat)>4*2 ∧ (8 : Nat)=4*2 := by decide

#print axioms labelCap
#print axioms oneSource
#print axioms remaining

#print axioms ownerBudget
#print axioms starBudgets
