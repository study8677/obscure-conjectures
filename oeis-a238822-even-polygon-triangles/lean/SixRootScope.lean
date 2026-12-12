import Lean
import TreeReduction

/-! The six-term specialization adapts the already-published A401089
cutoff and residue-normalization infrastructure, with residual modulus 6 or 30. -/
namespace A238822Even.SixRootScope

open Lean.Grind
open A401089
attribute [local instance] Ring.intCast Semiring.natCast
open A401089.TreeReduction
open PrimitivePolynomial PolynomialFrobenius RootCharacterSum CRTCharacter GramTensor GenericGram

variable {A : Type} [CommRing A]

private theorem prime_le_six (p : Nat) (hp : Prime p) (h : p≤6) :
    p=2 ∨ p=3 ∨ p=5 := by
  rcases prime_le_ten p hp (by omega) with e|e|e|e <;> omega

private theorem prime_three : Prime 3 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have h := Nat.le_of_dvd (by decide : 0<3) hd
  have h0 := Nat.pos_of_dvd_of_pos hd (by decide : 0<3)
  have h2 : d≠2 := by intro e; subst d; exact (by decide : ¬2∣3) hd
  omega

private theorem prime_divisor_thirty (p : Nat) (hp : Prime p) (h : p∣30) :
    p=2 ∨ p=3 ∨ p=5 := by
  have hd : p∣2*(3*5) := h
  have p0 := hp.1
  rcases prime_dvd_mul hp hd with h2|hb
  · exact Or.inl (by have a := Nat.le_of_dvd (by decide : 0<2) h2; omega)
  rcases prime_dvd_mul hp hb with h3|h5
  · have a := Nat.le_of_dvd (by decide : 0<3) h3
    have b : p≠2 := by intro e; subst p; exact (by decide : ¬2∣3) h3
    exact Or.inr (Or.inl (by omega))
  · have a := Nat.le_of_dvd (by decide : 0<5) h5
    rcases prime_le_six p hp (by omega) with e|e|e
    · subst p
      exact False.elim ((by decide : ¬2∣5) h5)
    · subst p
      exact False.elim ((by decide : ¬3∣5) h5)
    · exact Or.inr (Or.inr e)

private theorem gcd_thirty_prime_power (p a : Nat) (hp : Prime p) (hle : p≤6) :
    Nat.gcd (p^(a+1)) 30=p := by
  have h (c : Nat) (hc : c*p=30) (hpC : Nat.Coprime p c) :
      Nat.gcd (p^(a+1)) 30=p := by
    rw [← hc,Nat.pow_succ,Nat.gcd_mul_right,(hpC.pow_left a).gcd_eq_one,Nat.one_mul]
  rcases prime_le_six p hp hle with e|e|e
  · subst p; exact h 15 (by decide) (by decide)
  · subst p; exact h 10 (by decide) (by decide)
  · subst p; exact h 6 (by decide) (by decide)

theorem cutoff_six_gcd (m : Nat) (T : FactorTree m) :
    cutoffModulus 6 T * Nat.gcd m 30=m := by
  induction T with
  | leaf p a hp =>
    simp only [cutoffModulus]
    split
    next big =>
      have hD : ¬p∣30 := fun h => by
        rcases prime_divisor_thirty p hp h with e|e|e <;> omega
      rw [((prime_power_units p a 30 hp).mpr hD).symm.gcd_eq_one,Nat.mul_one]
    next hle =>
      rw [gcd_thirty_prime_power p a hp (by omega),Nat.pow_succ]
  | branch m n hm hn hc l r ihL ihR =>
    simp only [cutoffModulus,hc.mul_gcd]
    rw [show cutoffModulus 6 l*cutoffModulus 6 r*(m.gcd 30*n.gcd 30)=
      (cutoffModulus 6 l*m.gcd 30)*(cutoffModulus 6 r*n.gcd 30) by grind,ihL,ihR]

theorem six_terms_triangle_modulus (x : A) (n : Nat) (hn : 0<n)
    (hx : IsExactRoot x (6*n))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Coeff) (terms : List Nat) (hterms : terms.length≤6)
    (hsupp : ∀ k, f k≠0 → k∈terms) :
    HereditarySplit x (6*n) f (n / Nat.gcd n 5) := by
  have h : ∀ M, (2∣M) → (3∣M) → ∀ T : FactorTree M, IsExactRoot x M →
      HereditarySplit x M f (cutoffModulus 6 T) := by
    intro M h2 h3 T hX
    cases T with
    | leaf p a hp =>
      have h2' := prime_dvd_pow prime_two (a+1) h2
      have h3' := prime_dvd_pow prime_three (a+1) h3
      have e2 : 2=p := (hp.2 _ h2').resolve_left (by decide)
      have e3 : 3=p := (hp.2 _ h3').resolve_left (by decide)
      omega
    | branch m n hm hn hc L R =>
      exact tree_cutoff_of_branch x f terms 6 hterms hsupp hInt dom m n L R hm hn hc hX
  obtain ⟨T⟩ := factorTree_exists (6*n) (by omega)
  have he := cutoff_six_gcd (6*n) T
  have hg : Nat.gcd (6*n) 30=6*Nat.gcd n 5 := Nat.gcd_mul_left 6 n 5
  have hp : 0<Nat.gcd (6*n) 30 := Nat.gcd_pos_of_pos_left _ (by omega)
  have heq : cutoffModulus 6 T = n / Nat.gcd n 5 := by
    calc
      cutoffModulus 6 T = (6*n)/Nat.gcd (6*n) 30 := by
        rw [← Nat.mul_div_cancel (cutoffModulus 6 T) hp,he]
      _ = n / Nat.gcd n 5 := by rw [hg,Nat.mul_div_mul_left _ _ (by decide : 0<6)]
  rw [← heq]
  exact h (6*n) (Nat.dvd_trans (by decide : 2∣6) (Nat.dvd_mul_right _ _))
    (Nat.dvd_trans (by decide : 3∣6) (Nat.dvd_mul_right _ _)) T hx

theorem six_powers_split_normalized (x : A) (n : Nat) (hn : 0<n)
    (hx : IsExactRoot x (6*n))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (terms : List Nat) (hterms : terms.length≤6)
    (hB : ∀ k∈terms, k<6*n) (hzero : sumR terms (fun k => x^k)=0) :
    let d := Nat.gcd n 5
    let q := n/d
    IsExactRoot (x^q) (6*d) ∧
    ∀ t, t<q → ZeroAt (x^q) (normalizedClass q (6*d) (coefficientsOf terms) t) := by
  let d := Nat.gcd n 5
  let q := n/d
  have hd : 0<d := Nat.gcd_pos_of_pos_left 5 hn
  have hq : 0<q := (Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n 5)) hd)
  have hmul : q*(6*d)=6*n := by
    have he : q*d=n := Nat.div_mul_cancel (Nat.gcd_dvd_left n 5)
    rw [show q*(6*d)=6*(q*d) by grind,he]
  have hUnit : IsExactRoot x (q*(6*d)) := hmul.symm ▸ hx
  have hF := coefficientsOf_upper terms (6*n) hB
  have hz : ZeroAt x (coefficientsOf terms) := ⟨6*n,hF,by
    rw [horner_coefficientsOf x terms (6*n) hB,hzero]⟩
  have hp := six_terms_triangle_modulus x n hn hx hInt dom _ terms hterms
    (coefficientsOf_supported terms) _ hF (fun _ h => h) hz
  refine ⟨root_power_block x q (6*d) hq hUnit,?_⟩
  intro t ht
  have hh : ZeroAt x (mask (q*(6*d)) q (coefficientsOf terms) t) := by rw [hmul]; exact hp t
  have hOne : (1:A)≠0 := by simpa [Ring.intCast_one] using hInt 1 (by decide)
  exact (zero_iff_normalizedClass x q (6*d) hq (by omega) _ _ ht hUnit.1 hOne dom).mp hh


theorem six_powers_split_normalized_sums (x : A) (n : Nat) (hn : 0<n)
    (hx : IsExactRoot x (6*n))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (terms : List Nat) (hterms : terms.length≤6)
    (hB : ∀ k∈terms, k<6*n) (hzero : sumR terms (fun k => x^k)=0) :
    let d := Nat.gcd n 5
    let q := n/d
    IsExactRoot (x^q) (6*d) ∧
    ∀ t, t<q → sumR (normalizedTerms q t terms) (fun j => (x^q)^j)=0 := by
  obtain ⟨hRoot,hZero⟩ := six_powers_split_normalized x n hn hx hInt dom terms hterms hB hzero
  refine ⟨hRoot,?_⟩
  intro t ht
  let d := Nat.gcd n 5
  let q := n/d
  have hd : 0<d := Nat.gcd_pos_of_pos_left 5 hn
  have hq : 0<q := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n 5)) hd
  have hN : q*(6*d)=6*n := by
    have he : q*d=n := Nat.div_mul_cancel (Nat.gcd_dvd_left n 5)
    rw [show q*(6*d)=6*(q*d) by grind,he]
  have hB' (k : Nat) (hk : k∈terms) : k<q*(6*d) := by rw [hN]; exact hB k hk
  have hJ := normalizedTerms_bounded q (6*d) t hq terms hB'
  have hz := hZero t ht
  rw [normalizedClass_coefficientsOf q (6*d) t hq ht terms hB'] at hz
  have he := zeroAt_bound (x^q) _ (6*d) (coefficientsOf_upper _ _ hJ) hz
  rwa [horner_coefficientsOf (x^q) _ _ hJ] at he


end A238822Even.SixRootScope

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
