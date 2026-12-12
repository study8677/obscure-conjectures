import SelfFibres
import SixRootScope

namespace A238822Even.ResidueLift
open Lean.Grind A401089 RootCharacterSum PolynomialFrobenius TreeReduction SixRootScope
attribute [local instance] Ring.intCast Semiring.natCast
variable {A : Type} [CommRing A]

private theorem has_fibre (q r : Nat) (xs : List Nat) (h : r∈xs) :
    0<(normalizedTerms q (r%q) xs).length := by
  rw [length_normalized_count]
  exact List.count_pos_iff.mpr (List.mem_map.mpr ⟨r,h,rfl⟩)

/-- Every six-root relation associated to three chord radii is stable under
a half or third turn, or has the finite exceptional normal form. -/
theorem ambient_necessity (n a b c : Nat) (hn : 0<n)
    (a0 : 0<a) (aN : a<6*n) (b0 : 0<b) (bN : b<6*n) (c0 : 0<c) (cN : c<6*n)
    (x : A) (hx : IsExactRoot x (6*n))
    (hInt : ∀ z : Int, z≠0 → (z:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (hz : sumR (signed (6*n) a b c) (fun j => x^j)=0) :
    Stable (6*n) (3*n) (signed (6*n) a b c) ∨
    Stable (6*n) (2*n) (signed (6*n) a b c) ∨
    ExceptionalFibre (n/Nat.gcd n 5) (Nat.gcd n 5) a b c := by
  let d := Nat.gcd n 5
  let q := n/d
  let m := 6*d
  let xs := signed (6*n) a b c
  have hd : d=1∨d=5 := prime_five.2 d (Nat.gcd_dvd_right n 5)
  have dp : 0<d := Nat.gcd_pos_of_pos_left 5 hn
  have q0 : 0<q := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n 5)) dp
  have qd : q*d=n := Nat.div_mul_cancel (Nat.gcd_dvd_left n 5)
  have qM : q*m=6*n := by
    change q*(6*d)=6*n
    rw [show q*(6*d)=6*(q*d) by ac_rfl,qd]
  have half : q*(m/2)=3*n := by
    have E : m/2=3*d := by dsimp [m]; omega
    rw [E,show q*(3*d)=3*(q*d) by ac_rfl,qd]
  have third : q*(m/3)=2*n := by
    have E : m/3=2*d := by dsimp [m]; omega
    rw [E,show q*(2*d)=2*(q*d) by ac_rfl,qd]
  have raw := signed_exponents_bound a0 aN b0 bN c0 cN
  have parts := six_powers_split_normalized_sums x n hn hx hInt dom xs (by simp [xs,signed]) raw hz
  change IsExactRoot (x^q) m ∧ ∀ t, t<q →
    sumR (normalizedTerms q t xs) (fun j => (x^q)^j)=0 at parts
  have aM : a<q*m := by rwa [qM]
  have bM : b<q*m := by rwa [qM]
  have cM : c<q*m := by rwa [qM]
  by_cases h : conjugateLabel q (a%q)=a%q ∧ conjugateLabel q (b%q)=b%q ∧
      conjugateLabel q (c%q)=c%q
  · have H := allself_stable_or_exceptional q0 hd a0 aM b0 bM c0 cM
      h.1 h.2.1 h.2.2 (x^q) parts.1 hInt dom (by rw [qM]; exact parts.2)
    change Stable (q*m) (q*(m/2)) (signed (q*m) a b c) ∨
      Stable (q*m) (q*(m/3)) (signed (q*m) a b c) ∨ ExceptionalFibre q d a b c at H
    rwa [half,third,qM] at H
  · have other : ∃ t, t<q ∧ conjugateLabel q t≠t ∧ 0<(normalizedTerms q t xs).length := by
      by_cases ha : conjugateLabel q (a%q)=a%q
      · by_cases hb : conjugateLabel q (b%q)=b%q
        · have hc : conjugateLabel q (c%q)≠c%q := fun hc=>h ⟨ha,hb,hc⟩
          exact ⟨c%q,Nat.mod_lt _ q0,hc,has_fibre q c xs (by simp [xs,signed])⟩
        · exact ⟨b%q,Nat.mod_lt _ q0,hb,has_fibre q b xs (by simp [xs,signed])⟩
      · exact ⟨a%q,Nat.mod_lt _ q0,ha,has_fibre q a xs (by simp [xs,signed])⟩
    have H := nonself_stable q0 hd a0 aM b0 bM c0 cM (x^q) parts.1 hInt dom
      (by rw [qM]; exact parts.2) (by rw [qM]; exact other)
    change Stable (q*m) (q*(m/2)) (signed (q*m) a b c) ∨
      Stable (q*m) (q*(m/3)) (signed (q*m) a b c) at H
    rw [half,third,qM] at H
    exact H.elim Or.inl (fun T=>Or.inr (Or.inl T))

end A238822Even.ResidueLift

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
