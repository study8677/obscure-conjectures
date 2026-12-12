import PentagonResidues

namespace A401089.NonSelfResidues
open Lean.Grind TreeReduction PentagonResidues

theorem quotient_sum_distinct_residues (a b q r s t u : Nat) (hq : 0<q) (ht : 0<t)
    (ha : a%q=r) (hb : b%q=s)
    (h : (a+b)%(q*t)=(q*u)%(q*t)) :
    (a/q+b/q+(r+s)/q)%t=u%t := by
  have hS : a+b=(r+s)+q*(a/q+b/q) := by
    have h1 := Nat.mod_add_div a q
    have h2 := Nat.mod_add_div b q
    rw [ha] at h1
    rw [hb] at h2
    grind
  have hQ : (a+b)/q=a/q+b/q+(r+s)/q := by
    conv => lhs; rw [hS,Nat.add_mul_div_left _ _ hq,Nat.add_comm]
  have hD (k : Nat) : (k%(q*t))/q=(k/q)%t := by
    rw [combined_low_digits k q t hq ht,Nat.add_mul_div_left _ _ hq,
      Nat.div_eq_of_lt (Nat.mod_lt k hq),Nat.zero_add]
  have hE := congrArg (·/q) h
  rwa [hD,hD,hQ,Nat.mul_div_cancel_left _ hq] at hE

def labelScale (D : Nat) : Nat := if D=1 then 3 else 1
def leftLabel (D u : Nat) : Nat := (labelScale D*u)%5
def rightLabel (D v : Nat) : Nat := (labelScale D*(v+1))%5

theorem signed_pair_normalization (a b q r D k : Nat) (hq : 0<q)
    (_hr0 : 0<r) (hr : r<q) (hD : D=1 ∨ D=3)
    (ha : a%q=r) (hb : b%q=q-r)
    (h : (a+b)%(q*(10*D))=(q*(8*D*k))%(q*(10*D))) :
    (a/q+b/q)%(2*D)=2*D-1 ∧
      (leftLabel D (a/q)+rightLabel D (b/q))%5=(4*k)%5 := by
  have hT : 0<10*D := by omega
  have H := quotient_sum_distinct_residues a b q r (q-r) (10*D) (8*D*k) hq hT ha hb h
  rw [show r+(q-r)=q by omega,Nat.div_self hq] at H
  rcases hD with rfl | rfl
  · change (a/q+b/q+1)%10=(8*k)%10 at H
    change (a/q+b/q)%2=1 ∧ ((3*(a/q))%5+(3*(b/q+1))%5)%5=(4*k)%5
    omega
  · change (a/q+b/q+1)%30=(24*k)%30 at H
    simp only [leftLabel,rightLabel,labelScale, show (3:Nat)≠1 by decide,ite_false,Nat.one_mul]
    change (a/q+b/q)%6=5 ∧ ((a/q)%5+(b/q+1)%5)%5=(4*k)%5
    omega

theorem signed_pentagon_exponents (n q r D k : Nat) (hN : n=q*D) (hq : 0<q)
    (hr0 : 0<r) (hr : r<q) (hD : D=1 ∨ D=3)
    (e : Nat→Nat) (he : e k≤10*n)
    (a b : Nat)
    (hPair : (a=plusExp n e k ∧ b=minusExp n e k) ∨
       (a=minusExp n e k ∧ b=plusExp n e k))
    (ha : a%q=r) (hb : b%q=q-r) :
    (a/q+b/q)%(2*D)=2*D-1 ∧
      (leftLabel D (a/q)+rightLabel D (b/q))%5=(4*k)%5 := by
  apply signed_pair_normalization a b q r D k hq hr0 hr hD ha hb
  have hSum := pair_phase n e k he
  have qM : 10*n=q*(10*D) := by rw [hN]; grind
  have qK : 8*n*k=q*(8*D*k) := by rw [hN]; grind
  rw [← qM,← qK]
  rcases hPair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hSum
  · rwa [Nat.add_comm]


theorem residue_partner (a b q r : Nat) (hq : 0<q)
    (hr0 : 0<r) (hr : r<q) (ho : (a+b)%q=0) (ha : a%q=r) :
    b%q=q-r := by
  have H : (r+b%q)%q=0 := by rwa [Nat.add_mod,ha] at ho
  have hB := Nat.mod_lt b hq
  by_cases h : r+b%q<q
  · rw [Nat.mod_eq_of_lt h] at H
    omega
  · have he : r+b%q=(r+b%q-q)+q := by omega
    have hL : r+b%q-q<q := by omega
    conv at H => lhs; rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt hL]
    omega

theorem right_from_left_label (D u v k : Nat)
    (h : (leftLabel D u+rightLabel D v)%5=(4*k)%5) :
    rightLabel D v=(20+4*k-leftLabel D u)%5 := by
  have h1 : leftLabel D u<5 := Nat.mod_lt _ (by decide)
  have h2 : rightLabel D v<5 := Nat.mod_lt _ (by decide)
  omega

end A401089.NonSelfResidues
