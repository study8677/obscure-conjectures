import TreeReduction

namespace A401089.FiveBucketAlgebra
open Lean.Grind PrimitivePolynomial PolynomialFrobenius RootCharacterSum GenericGram TreeReduction
attribute [local instance] Ring.intCast Semiring.natCast

variable {A : Type} [CommRing A]

theorem powers_nonzero (z : A) (n k : Nat) (hn : 0<n) (hz : z^n=1) (hOne : (1:A)≠0) :
    z^k≠0 := by
  intro h
  have hz' : z^k*(1:A)=z^k*0 := by rw [h,Semiring.zero_mul,Semiring.zero_mul]
  exact hOne (root_left_cancel z _ _ n k hn hz hz')

theorem five_bin_mass (xs : List Nat) (h : ∀ i∈xs, i<5) :
    xs.count 0+xs.count 1+xs.count 2+xs.count 3+xs.count 4=xs.length := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    have hK := h k List.mem_cons_self
    have htail := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have hs : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

theorem crtBucketExponents_length (p n j : Nat) (xs : List Nat) :
    (crtBucketExponents p n j xs).length=(xs.map (·%p)).count j := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    by_cases h : k%p=j <;> simp [crtBucketExponents,h,ih]

theorem five_full_or_no_singletons (z : A) (n : Nat) (hn : 0<n) (hz : z^n=1)
    (hOne : (1:A)≠0) (terms : List Nat) (hlen : terms.length≤5)
    (hall : ∀ i, i<5 → sumR (crtBucketExponents 5 n i terms) (fun k => z^k) =
      sumR (crtBucketExponents 5 n 4 terms) (fun k => z^k)) :
    let counts := (terms.map (·%5)).count
    (∀ j, j<5 → counts j=1) ∨ (∀ j, j<5 → counts j≠1) := by
  dsimp only
  let counts := (terms.map (·%5)).count
  have mass := five_bin_mass (terms.map (·%5)) (by
    intro a ha
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    exact Nat.mod_lt _ (by decide))
  rw [List.length_map] at mass
  change counts 0+counts 1+counts 2+counts 3+counts 4=terms.length at mass
  by_cases hE : ∃ j, j<5 ∧ counts j=0
  · right
    obtain ⟨j,hj,hj0⟩ := hE
    have he : (crtBucketExponents 5 n j terms).length=0 := (crtBucketExponents_length _ _ _ _).trans hj0
    have hnil : crtBucketExponents 5 n j terms=[] := List.length_eq_zero_iff.mp he
    have H := hall j hj
    rw [hnil] at H
    change 0=_ at H
    intro i hi hS
    have hh : (crtBucketExponents 5 n i terms).length=1 := (crtBucketExponents_length _ _ _ _).trans hS
    obtain ⟨k,hk⟩ := list_length_one_singleton _ hh
    have hZ := hall i hi
    rw [← H,hk] at hZ
    change z^k+0=0 at hZ
    rw [Semiring.add_zero] at hZ
    exact powers_nonzero z n k hn hz hOne hZ
  · left
    have cpos (i : Nat) (hi : i<5) : 0<counts i := by
      have h : counts i≠0 := fun h => hE ⟨i,hi,h⟩
      omega
    have h0 := cpos 0 (by decide)
    have h1 := cpos 1 (by decide)
    have h2 := cpos 2 (by decide)
    have h3 := cpos 3 (by decide)
    have h4 := cpos 4 (by decide)
    intro i hi
    change counts i=1
    have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl <;> omega

theorem five_bucket_shape (x z : A) (n : Nat) (T : FactorTree n) (hn : 1<n) (hc : Nat.Coprime 5 n)
    (hx : IsExactRoot x (5*n)) (hz : IsExactRoot z n)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (terms : List Nat) (hB : ∀ k∈terms, k<5*n) (hzero : sumR terms (fun k => x^k)=0)
    (hlen : terms.length≤5) :
    let counts := (terms.map (·%5)).count
    (∀ j, j<5 → counts j=1) ∨ (∀ j, j<5 → counts j≠1) := by
  have hOne : (1:A)≠0 := by simpa only [Ring.intCast_one] using hInt 1 (by decide)
  exact five_full_or_no_singletons z n (by omega) hz.1 hOne terms hlen
    (prime_axis_bucket_sums_equal x z 5 n prime_five T hn hc hx hz hInt dom terms hB hzero)


theorem crt_bucket_mem (p n j : Nat) (terms : List Nat) (v : Nat) :
    v∈crtBucketExponents p n j terms ↔ ∃ k∈terms, k%p=j ∧ k%n=v := by
  induction terms with
  | nil => simp [crtBucketExponents]
  | cons k ks ih =>
    by_cases h : k%p=j
    · rw [crtBucketExponents,ite_eq_left h,List.mem_cons,ih]
      constructor
      · rintro (rfl | ⟨k',hk',h1,h2⟩)
        · exact ⟨k,List.mem_cons_self,h,rfl⟩
        · exact ⟨k',List.mem_cons_of_mem _ hk',h1,h2⟩
      · rintro ⟨k',hk',h1,h2⟩
        rcases List.mem_cons.mp hk' with rfl | hk'
        · exact Or.inl h2.symm
        · exact Or.inr ⟨k',hk',h1,h2⟩
    · rw [crtBucketExponents,ite_eq_right h,ih]
      constructor
      · rintro ⟨k',hk',h1,h2⟩
        exact ⟨k',List.mem_cons_of_mem _ hk',h1,h2⟩
      · rintro ⟨k',hk',h1,h2⟩
        rcases List.mem_cons.mp hk' with rfl | hk'
        · exact False.elim (h h1)
        · exact ⟨k',hk',h1,h2⟩

theorem full_bucket_powers_equal (z : A) (n : Nat) (hz : z^n=1) (terms : List Nat)
    (hFull : ∀ j, j<5 → (terms.map (·%5)).count j=1)
    (hall : ∀ i, i<5 → sumR (crtBucketExponents 5 n i terms) (fun k => z^k) =
      sumR (crtBucketExponents 5 n 4 terms) (fun k => z^k)) :
    ∀ k∈terms, z^k=sumR (crtBucketExponents 5 n 4 terms) (fun k => z^k) := by
  intro k hk
  have hL := Nat.mod_lt k (by decide : 0<5)
  have hl : (crtBucketExponents 5 n (k%5) terms).length=1 :=
    (crtBucketExponents_length _ _ _ _).trans (hFull _ hL)
  have hK := (crt_bucket_mem 5 n (k%5) terms (k%n)).mpr ⟨k,hk,rfl,rfl⟩
  obtain ⟨j,hj⟩ := list_length_one_singleton _ hl
  rw [hj,List.mem_singleton] at hK
  have H := hall (k%5) hL
  rw [hj,← hK] at H
  change z^(k%n)+0=_ at H
  rw [Semiring.add_zero,← root_exponent z n k hz] at H
  exact H

theorem sumR_constant_cast (li : List Nat) (a : A) :
    sumR li (fun _ => a) = (li.length:A)*a := by
  induction li with
  | nil =>
    change (0:A)=((0:Nat):A)*a
    rw [Semiring.natCast_zero,Semiring.zero_mul]
  | cons t ts ih =>
    change a+sumR ts (fun _ => a)=((ts.length+1:Nat):A)*a
    rw [ih,Semiring.natCast_add,Semiring.natCast_one]
    grind

theorem full_from_equal_root_coefficients (z : A) (n c : Nat) (hn : 0<n) (hz : z^n=1)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0)
    (terms : List Nat) (hlen : terms.length=5) (hSame : ∀ k∈terms, z^k=z^c)
    (hall : ∀ i, i<5 → sumR (crtBucketExponents 5 n i terms) (fun k => z^k) =
      sumR (crtBucketExponents 5 n 4 terms) (fun k => z^k)) :
    ∀ i, i<5 → (terms.map (·%5)).count i=1 := by
  let counts := (terms.map (·%5)).count
  have mass := five_bin_mass (terms.map (·%5)) (by
    intro a ha
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    exact Nat.mod_lt _ (by decide))
  rw [List.length_map,hlen] at mass
  change counts 0+counts 1+counts 2+counts 3+counts 4=5 at mass
  have oneBucket (i : Nat) : sumR (crtBucketExponents 5 n i terms) (fun k => z^k) =
      (counts i:A)*z^c := by
    rw [sumR_congr _ _ (fun _ => z^c) (by
      intro k hk
      obtain ⟨a,ha,_,hK⟩ := (crt_bucket_mem _ _ _ _ _).mp hk
      rw [← hK,← root_exponent z n a hz]
      exact hSame a ha),sumR_constant_cast,crtBucketExponents_length]
  have equal (i : Nat) (hi : i<5) : counts i=counts 4 := by
    have h := hall i hi
    rw [oneBucket,oneBucket,CommSemiring.mul_comm _ (z^c),CommSemiring.mul_comm _ (z^c)] at h
    have hh := root_left_cancel z _ _ n c hn hz h
    apply Classical.byContradiction
    intro he
    let delta : Int := Int.ofNat (counts i)-Int.ofNat (counts 4)
    have hzN : (delta:A)=0 := by
      unfold delta
      rw [Ring.intCast_sub,Int.ofNat_eq_natCast,Int.ofNat_eq_natCast,Ring.intCast_natCast,Ring.intCast_natCast,hh]
      grind
    have hNE : delta≠0 := by
      intro hZ
      have hZ' : Int.ofNat (counts i)-Int.ofNat (counts 4)=0 := hZ
      exact he (Int.ofNat.inj (Int.sub_eq_zero.mp hZ'))
    exact hInt delta hNE hzN
  have h0 := equal 0 (by decide)
  have h1 := equal 1 (by decide)
  have h2 := equal 2 (by decide)
  have h3 := equal 3 (by decide)
  intro i hi
  change counts i=1
  rw [equal i hi]
  omega

theorem five_pair_full_propagates (z : A) (n c : Nat) (hn : 0<n) (hz : z^n=1)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (ps : List (Nat × Nat)) (hlen : ps.length=5)
    (hPair : ∀ t∈ps, (t.1+t.2)%n=c%n)
    (ha : ∀ j, j<5 → ((ps.map Prod.fst).map (·%5)).count j=1)
    (hA : ∀ i, i<5 → sumR (crtBucketExponents 5 n i (ps.map Prod.fst)) (fun k => z^k) =
      sumR (crtBucketExponents 5 n 4 (ps.map Prod.fst)) (fun k => z^k))
    (hB : ∀ i, i<5 → sumR (crtBucketExponents 5 n i (ps.map Prod.snd)) (fun k => z^k) =
      sumR (crtBucketExponents 5 n 4 (ps.map Prod.snd)) (fun k => z^k)) :
    ∀ j, j<5 → ((ps.map Prod.snd).map (·%5)).count j=1 := by
  have NE : ps≠[] := by intro h; simp [h] at hlen
  cases ps with
  | nil => exact False.elim (NE rfl)
  | cons p ps =>
    let parts := p::ps
    have hP : p∈parts := List.mem_cons_self
    have hFa := full_bucket_powers_equal z n hz (parts.map Prod.fst) ha hA
    have hFa0 := hFa p.1 (List.mem_map.mpr ⟨p,hP,rfl⟩)
    apply full_from_equal_root_coefficients z n p.2 hn hz hInt (parts.map Prod.snd) (by simpa [parts] using hlen) _ hB
    intro k hk
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp hk
    have hAeq := (hFa a.1 (List.mem_map.mpr ⟨a,ha',rfl⟩)).trans hFa0.symm
    have hPe (t : Nat×Nat) (ht : t∈parts) : z^t.1*z^t.2=z^c := by
      rw [← Semiring.pow_add,root_exponent z n (t.1+t.2) hz,hPair t ht,← root_exponent z n c hz]
    exact root_left_cancel z _ _ n p.1 hn hz (by
      rw [← hAeq,hPe a ha']; rw [hAeq,hPe p hP])


theorem root_product_const (z : A) (n a b c : Nat) (hz : z^n=1) (h : (a+b)%n=c%n) :
    z^a*z^b=z^c := by
  rw [← Semiring.pow_add,root_exponent z n (a+b) hz,h,← root_exponent z n c hz]

theorem paired_two_term_cancellation (z : A) (n c a₁ a₂ b₁ b₂ : Nat)
    (hn : 0<n) (hz : z^n=1) (h1 : (a₁+b₁)%n=c%n) (h2 : (a₂+b₂)%n=c%n)
    (hc : z^b₁+z^b₂=0) : z^a₁+z^a₂=0 := by
  have e1 := root_product_const z n a₁ b₁ c hz h1
  have e2 := root_product_const z n a₂ b₂ c hz h2
  apply root_left_cancel z _ _ n c hn hz
  calc
    z^c*(z^a₁+z^a₂) = (z^a₁*z^a₂)*(z^b₁+z^b₂) := by grind
    _=z^c*0 := by rw [hc,Semiring.mul_zero,Semiring.mul_zero]

theorem four_coefficients_alternate (a b c d : A) (hAB : a+b=0) (hCD : c+d=0)
    (hCross : (a+c=0 ∧ b+d=0) ∨ (a+d=0 ∧ b+c=0)) :
    (b= -a ∧ c= -a ∧ d=a) ∨ (b= -a ∧ c=a ∧ d= -a) := by
  rcases hCross with h | h <;> grind

end A401089.FiveBucketAlgebra
