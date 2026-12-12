import Std

namespace PrimitivePolynomial

abbrev Coeff := Nat → Int

def accum (indices : List Nat) (f : Nat → Int) : Int :=
  (indices.map f).sum

theorem accum_congr (indices : List Nat) (f g : Nat → Int)
    (h : ∀ i ∈ indices, f i = g i) :
    accum indices f = accum indices g := by
  unfold accum
  rw [List.map_congr_left h]

theorem accum_add (xs : List Nat) (f g : Nat → Int) :
    accum xs (fun i => f i + g i) = accum xs f + accum xs g := by
  induction xs with
  | nil => simp [accum]
  | cons x xs ih =>
    simp only [accum, List.map_cons, List.sum_cons] at *
    omega

theorem accum_scale (xs : List Nat) (s : Int) (f : Nat → Int) :
    accum xs (fun i => s*f i) = s*accum xs f := by
  induction xs with
  | nil => simp [accum]
  | cons x xs ih =>
    simp only [accum, List.map_cons, List.sum_cons] at *
    rw [ih, Int.mul_add]

def mul (f g : Coeff) (n : Nat) : Int :=
  accum (List.range (n+1)) fun i => f i * g (n-i)

def euler (f : Coeff) (n : Nat) : Int := (n : Int) * f n

def monomial (N : Nat) (n : Nat) : Int := if n=N then 1 else 0

def scale (s : Int) (f : Coeff) : Coeff := fun n => s*f n

def sub (f g : Coeff) : Coeff := fun n => f n-g n

theorem mul_left_scale (s : Int) (f g : Coeff) (n : Nat) :
    mul (scale s f) g n = s * mul f g n := by
  simp only [mul, scale, Int.mul_assoc]
  exact accum_scale _ _ _

theorem mul_right_sub (s : Int) (f g h : Coeff) (n : Nat) :
    mul f (sub g (scale s h)) n = mul f g n - s*mul f h n := by
  simp only [mul, sub, scale, Int.mul_sub]
  have haux : ∀ i, f i * g (n-i) - f i * (s*h (n-i)) =
      f i * g (n-i) + (-s)*(f i * h (n-i)) := by
    intro i
    grind
  rw [accum_congr _ _ _ (fun i _ => haux i), accum_add, accum_scale]
  rw [Int.neg_mul]
  omega

theorem euler_product (f g : Coeff) (n : Nat) :
    euler (mul f g) n = mul (euler f) g n + mul f (euler g) n := by
  simp only [euler, mul]
  rw [← accum_scale, ← accum_add]
  apply accum_congr
  intro i hi
  have hi' : i ≤ n := by have hh := List.mem_range.mp hi; omega
  have hsum : (n : Int) = (i : Int) + ((n-i : Nat) : Int) := by omega
  rw [hsum]
  grind

theorem euler_monomial (N n : Nat) :
    euler (sub (monomial N) (monomial 0)) n = (N : Int) * monomial N n := by
  by_cases h : n=N
  · subst n
    by_cases h0 : N=0
    · subst N
      decide
    · simp [euler, sub, monomial, h0]
  · by_cases h0 : n=0
    · subst n
      simp [euler, sub, monomial, h]
    · simp [euler, sub, monomial, h, h0]

/-- If fg = X^N−1 and s*N = 1+t*p, then s*X*f' is an inverse
    to g modulo both f and p. This is the exact integral identity,
    before modular reduction. -/
theorem integer_inverse_identity (f g : Coeff) (N : Nat) (s t p : Int)
    (hfac : ∀ n, mul f g n = sub (monomial N) (monomial 0) n)
    (hs : s*(N : Int) = 1+t*p) (n : Nat) :
    mul (scale s (euler f)) g n =
      monomial 0 n + mul f (sub g (scale s (euler g))) n + t*p*monomial N n := by
  rw [mul_left_scale, mul_right_sub, hfac]
  have hder := euler_product f g n
  have hg : euler (mul f g) n = (N : Int)*monomial N n := by
    unfold euler
    rw [hfac]
    exact euler_monomial N n
  rw [hg] at hder
  have hsolve : mul (euler f) g n = (N : Int)*monomial N n-mul f (euler g) n := by
    omega
  rw [hsolve, Int.mul_sub, ← Int.mul_assoc s, hs, Int.add_mul, Int.one_mul]
  unfold sub
  omega

theorem accum_dvd (p : Int) (indices : List Nat) (f : Nat → Int)
    (h : ∀ i ∈ indices, p ∣ f i) : p ∣ accum indices f := by
  induction indices with
  | nil => simp [accum]
  | cons x xs ih =>
    simp only [accum, List.map_cons, List.sum_cons]
    exact Int.dvd_add (h x (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem accum_only (indices : List Nat) (a : Nat) (c : Int)
    (hn : indices.Nodup) :
    accum indices (fun i => if i=a then c else 0) =
      (if a ∈ indices then c else 0) := by
  induction indices with
  | nil => simp [accum]
  | cons x xs ih =>
    have hh := List.nodup_cons.mp hn
    simp only [accum, List.map_cons, List.sum_cons, List.mem_cons] at *
    by_cases he : x=a
    · subst x
      simp [ih hh.2, hh.1]
    · have hne : a≠x := Ne.symm he
      simp [he,hne,ih hh.2]

/-- The lowest remaining coefficient of a product modulo p.
    All other convolution contributions have a factor divisible by p. -/
theorem least_coeff_product (p : Int) (f g : Coeff) (a b : Nat)
    (hf : ∀ i, i<a → p ∣ f i) (hg : ∀ j, j<b → p ∣ g j) :
    p ∣ mul f g (a+b) - f a * g b := by
  let r := List.range (a+b+1)
  let pivot : Nat → Int := fun i => if i=a then f a*g b else 0
  let err : Nat → Int := fun i => f i*g (a+b-i)-pivot i
  have hdiv : p ∣ accum r err := by
    apply accum_dvd
    intro i hi
    by_cases h : i=a
    · subst i
      simp [err,pivot]
    · have hcases : i<a ∨ a<i := by omega
      rcases hcases with hh | hh
      · simpa [err,pivot,h] using Int.dvd_trans (hf i hh) (Int.dvd_mul_right _ _)
      · have hi' : i<a+b+1 := List.mem_range.mp hi
        have hj' : a+b-i < b := by omega
        simpa [err,pivot,h] using Int.dvd_trans (hg (a+b-i) hj') (Int.dvd_mul_left _ _)
  have hsum : (fun i => f i*g (a+b-i)) = fun i => err i+pivot i := by
    funext i
    simp [err]
  have honly : accum r pivot = f a*g b := by
    have he : a∈r := List.mem_range.mpr (by omega)
    simpa [pivot, he] using accum_only r a (f a*g b) List.nodup_range
  unfold mul
  change p ∣ accum r (fun i => f i*g (a+b-i))-f a*g b
  rw [hsum,accum_add,honly]
  simpa using hdiv

def Prime (p : Nat) : Prop := 1<p ∧ ∀ d, d∣p → d=1 ∨ d=p

theorem noZeroDivisorsMod {p : Nat} (hp : Prime p) {a b : Int}
    (ha : ¬ (p : Int) ∣ a) (hb : ¬ (p : Int) ∣ b) :
    ¬ (p : Int) ∣ a*b := by
  intro h
  have h1 : Nat.Coprime p a.natAbs := by
    rcases hp.2 _ (Nat.gcd_dvd_left p a.natAbs) with h' | h'
    · exact h'
    · have hd := Nat.gcd_dvd_right p a.natAbs
      rw [h'] at hd
      exact False.elim (ha (Int.ofNat_dvd_left.mpr hd))
  have h2 : p ∣ a.natAbs*b.natAbs := by
    have hh := Int.natAbs_dvd_natAbs.mpr h
    simpa only [Int.natAbs_natCast,Int.natAbs_mul] using hh
  exact hb (Int.ofNat_dvd_left.mpr (h1.dvd_of_dvd_mul_left h2))

theorem least_witness (P : Nat → Prop) (w : Nat) (hw : P w) :
    ∃ k, P k ∧ ∀ i, i<k → ¬ P i := by
  classical
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases h : ∃ i, i<w ∧ P i
    · obtain ⟨i, hi, hp⟩ := h
      exact ih i hi hp
    · exact ⟨w,hw,fun i hi hp => h ⟨i,hi,hp⟩⟩

theorem nonzero_product_mod (p : Nat) (hp : Prime p) (f g : Coeff)
    (hf : ∃ i, ¬ (p : Int) ∣ f i) (hg : ∃ i, ¬ (p : Int) ∣ g i) :
    ∃ n, ¬ (p : Int) ∣ mul f g n := by
  classical
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  obtain ⟨a, ha, hA⟩ := least_witness (fun k => ¬ (p : Int) ∣ f k) i hi
  obtain ⟨b, hb, hB⟩ := least_witness (fun k => ¬ (p : Int) ∣ g k) j hj
  have h := least_coeff_product (p : Int) f g a b
    (fun i hi => Classical.byContradiction (hA i hi))
    (fun j hj => Classical.byContradiction (hB j hj))
  refine ⟨a+b, ?_⟩
  intro hz
  have hd := Int.dvd_sub hz h
  have hEq : mul f g (a+b) - (mul f g (a+b)-f a*g b) = f a*g b := by omega
  rw [hEq] at hd
  exact noZeroDivisorsMod hp ha hb hd

theorem has_prime_divisor (n : Nat) (hn : 1<n) : ∃ p, Prime p ∧ p∣n := by
  obtain ⟨p, ⟨hp, hpn⟩, hmin⟩ :=
    least_witness (fun d => 1<d ∧ d∣n) n ⟨hn, Nat.dvd_refl n⟩
  refine ⟨p, ⟨hp, ?_⟩, hpn⟩
  intro d hdp
  have h1 := Nat.le_of_dvd (by omega : 0<p) hdp
  by_cases h2 : d=1
  · exact Or.inl h2
  · right
    by_cases he : d=p
    · exact he
    · have hdpos := Nat.pos_of_dvd_of_pos hdp (by omega : 0<p)
      exact False.elim (hmin d (by omega) ⟨by omega,Nat.dvd_trans hdp hpn⟩)

theorem prime_iteration (P : Nat → Prop) (N : Nat) (h1 : P 1)
    (hstep : ∀ k p, P k → Prime p → ¬ p∣N → P (k*p)) :
    ∀ a, 0<a → Nat.Coprime a N → P a := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro hpos hco
    by_cases hA : a=1
    · simpa [hA] using h1
    · obtain ⟨p, hp, ⟨k,hk⟩⟩ := has_prime_divisor a (by omega)
      subst a
      have hkpos : 0<k := by
        by_cases hz : k=0
        · simp [hz] at hpos
        · omega
      have hlt : k < p*k := by simpa using Nat.mul_lt_mul_of_pos_right hp.1 hkpos
      have hPn : ¬ p∣N := by
        intro hdiv
        exact (Nat.not_coprime_of_dvd_of_dvd hp.1 (Nat.dvd_mul_right _ _) hdiv) hco
      simpa [Nat.mul_comm] using hstep k p (ih k hlt hkpos hco.coprime_mul_left) hp hPn

/-- Denominator clearing: a product of two primitive integer coefficient
sequences cannot equal a polynomial with all coefficients divisible by a prime. -/
theorem primitive_clearing (f g H : Coeff) (D E : Nat)
    (hD : 0<D) (hE : 0<E)
    (hf : ∀ p, Prime p → ∃ i, ¬ (p : Int)∣f i)
    (hg : ∀ p, Prime p → ∃ i, ¬ (p : Int)∣g i)
    (hmul : ∀ i, mul f g i = (D*E : Nat) * H i) :
    D=1 ∧ E=1 := by
  have hh : D*E=1 := by
    by_cases he : D*E=1
    · exact he
    · have hpos := Nat.mul_pos hD hE
      obtain ⟨p,hp,hdiv⟩ := has_prime_divisor (D*E) (by omega)
      obtain ⟨i,hi⟩ := nonzero_product_mod p hp f g (hf p hp) (hg p hp)
      have hs : (p : Int)∣(D*E : Nat) := Int.natCast_dvd_natCast.mpr hdiv
      exact False.elim (hi (hmul i ▸ Int.dvd_trans hs (Int.dvd_mul_right _ _)))
  exact ⟨Nat.eq_one_of_mul_eq_one_right hh,Nat.eq_one_of_mul_eq_one_left hh⟩

theorem bezout (m n : Nat) :
    ∃ u v : Int, u*(m : Int)+v*(n : Int)=(Nat.gcd m n : Int) := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    by_cases h : m=0
    · subst m
      exact ⟨0,1,by simp⟩
    · have hm : 0<m := by omega
      obtain ⟨u,v,hv⟩ := ih (n%m) (Nat.mod_lt n hm) m
      refine ⟨v-u*(n/m : Nat),u,?_⟩
      rw [Nat.gcd_rec]
      have hdecomp : (n : Int) = ((n%m : Nat) : Int) +
          ((n/m : Nat) : Int)*(m : Int) := by
        exact_mod_cast (Nat.mod_add_div n m).symm |>.trans (by rw [Nat.mul_comm m])
      rw [hdecomp]
      calc
        (v-u*(n/m : Nat))*(m : Int)+u*(((n%m : Nat) : Int)+((n/m : Nat) : Int)*(m : Int))
            = u*(n%m : Nat)+v*(m : Int) := by grind
        _ = (Nat.gcd (n % m) m : Int) := hv

theorem prime_inverse_scalars (p N : Nat) (hp : Prime p) (h : ¬ p ∣ N) :
    ∃ s t : Int, s*(N : Int)=1+t*(p : Int) := by
  have hco : Nat.gcd N p=1 := by
    rcases hp.2 _ (Nat.gcd_dvd_right N p) with h' | h'
    · exact h'
    · have hd := Nat.gcd_dvd_left N p
      rw [h'] at hd
      exact False.elim (h hd)
  obtain ⟨s,v,hsv⟩ := bezout N p
  refine ⟨s,-v,?_⟩
  rw [hco] at hsv
  simp only [Int.neg_mul]
  omega

def add (f g : Coeff) : Coeff := fun n => f n + g n

theorem mul_right_add (f g h : Coeff) (n : Nat) :
    mul f (add g h) n = mul f g n + mul f h n := by
  simp only [mul, add, Int.mul_add]
  exact accum_add _ _ _

theorem accum_zero (xs : List Nat) : accum xs (fun _ => 0)=0 := by
  induction xs with
  | nil => rfl
  | cons a as ih => simpa [accum] using ih

theorem mul_zero (f : Coeff) (n : Nat) : mul f (fun _ => 0) n=0 := by
  simp only [mul, Int.mul_zero, accum_zero]

theorem mul_monomial (f : Coeff) (c : Int) (k n : Nat) :
    mul f (scale c (monomial k)) n =
      if k≤n then c*f (n-k) else 0 := by
  simp only [mul, scale, monomial]
  by_cases h : k≤n
  · rw [ite_eq_left h]
    have hh : ∀ i ∈ List.range (n+1),
        f i * (c * (if n-i=k then (1 : Int) else 0)) =
          if i=n-k then c*f (n-k) else 0 := by
      intro i hi
      have hi' : i≤n := by have hm := List.mem_range.mp hi; omega
      by_cases he : i=n-k
      · have hsub : n-i=k := by omega
        rw [ite_eq_left hsub, ite_eq_left he, Int.mul_one, Int.mul_comm, he]
      · have hsub : n-i≠k := by omega
        simp [hsub,he]
    rw [accum_congr _ _ _ hh,accum_only _ _ _ List.nodup_range]
    have he : n-k ∈ List.range (n+1) := List.mem_range.mpr (by omega)
    rw [ite_eq_left he]
  · rw [ite_eq_right h]
    have hh : ∀ i ∈ List.range (n+1),
        f i * (c * (if n-i=k then (1 : Int) else 0)) = 0 := by
      intro i _
      have he : n-i≠k := by omega
      simp [he]
    rw [accum_congr _ _ _ hh]
    exact accum_zero _

def Upper (f : Coeff) (M : Nat) : Prop := ∀ n, M≤n → f n=0

/-- Monic integer long division. The remainder has degree below d;
    both output sequences have finite support. -/
theorem monic_division (f : Coeff) (d : Nat) (hm : f d=1)
    (hf : Upper f (d+1)) (M : Nat) (a : Coeff) (ha : Upper a M) :
    ∃ q r : Coeff, Upper q M ∧ Upper r d ∧ ∀ n, a n = mul f q n+r n := by
  induction M generalizing a with
  | zero =>
    refine ⟨fun _ => 0, a, (fun _ _ => rfl), (fun n _ => ha n (Nat.zero_le _)), ?_⟩
    intro n
    simp [mul_zero]
  | succ m ih =>
    by_cases hmd : m<d
    · refine ⟨fun _ => 0, a, (fun _ _ => rfl), (fun n hn => ha n (by omega)), ?_⟩
      intro n
      simp [mul_zero]
    · let Q := scale (a m) (monomial (m-d))
      let A := sub a (mul f Q)
      have hA : Upper A m := by
        intro n hn
        unfold A sub
        change a n-mul f (scale (a m) (monomial (m-d))) n=0
        rw [mul_monomial, ite_eq_left (by omega : m-d≤n)]
        by_cases he : n=m
        · subst n
          have hs : m-(m-d)=d := by omega
          simp [hs,hm]
        · have h0 := ha n (by omega)
          have h1 := hf (n-(m-d)) (by omega)
          simp [h0,h1]
      obtain ⟨q,r,hq,hr,he⟩ := ih A hA
      refine ⟨add Q q,r,?_ ,hr,?_⟩
      · intro n hn
        have hn' : n≠m-d := by omega
        simp [add,Q,scale,monomial,hn',hq n (by omega)]
      · intro n
        rw [mul_right_add]
        have he' := he n
        unfold A sub at he'
        omega

theorem highest_witness (P : Nat → Prop) (M : Nat) (h : ∃ i, i<M ∧ P i) :
    ∃ j, j<M ∧ P j ∧ ∀ k, j<k → k<M → ¬ P k := by
  classical
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases hm : P M
    · exact ⟨M,by omega,hm,by omega⟩
    · obtain ⟨i,hi,hP⟩ := h
      have hi' : i<M := by
        by_cases he : i=M
        · exact False.elim (hm (he ▸ hP))
        · omega
      obtain ⟨j,hj,hPj,hu⟩ := ih ⟨i,hi',hP⟩
      refine ⟨j,by omega,hPj,?_⟩
      intro k hjk hk
      by_cases he : k=M
      · exact he ▸ hm
      · exact hu k hjk (by omega)

theorem top_coeff_product (p : Int) (f g : Coeff) (a b : Nat)
    (hf : ∀ i, a<i → p ∣ f i) (hg : ∀ j, b<j → p ∣ g j) :
    p ∣ mul f g (a+b) - f a*g b := by
  let r := List.range (a+b+1)
  let pivot : Nat → Int := fun i => if i=a then f a*g b else 0
  let err : Nat → Int := fun i => f i*g (a+b-i)-pivot i
  have hdiv : p ∣ accum r err := by
    apply accum_dvd
    intro i _
    by_cases h : i=a
    · subst i
      simp [err,pivot]
    · have hcases : a<i ∨ i<a := by omega
      rcases hcases with hh | hh
      · simpa [err,pivot,h] using Int.dvd_trans (hf i hh) (Int.dvd_mul_right _ (g (a+b-i)))
      · have hj' : b<a+b-i := by omega
        simpa [err,pivot,h] using Int.dvd_trans (hg (a+b-i) hj') (Int.dvd_mul_left (f i) _)
  have hsum : (fun i => f i*g (a+b-i)) = fun i => err i+pivot i := by
    funext i
    simp [err]
  have honly : accum r pivot = f a*g b := by
    have he : a∈r := List.mem_range.mpr (by omega)
    simpa [pivot, he] using accum_only r a (f a*g b) List.nodup_range
  unfold mul
  change p ∣ accum r (fun i => f i*g (a+b-i))-f a*g b
  rw [hsum,accum_add,honly]
  simpa using hdiv

/-- A positive-degree monic polynomial cannot divide the constant one
    modulo p, irrespective of the chosen integer quotient. -/
theorem monic_not_divides_one_mod (p : Int) (hp : 1<p)
    (f q : Coeff) (d M : Nat) (hd : 0<d)
    (hm : f d=1) (hf : Upper f (d+1)) (hq : Upper q M) :
    ¬ ∀ n, p ∣ mul f q n-monomial 0 n := by
  classical
  intro h
  have hp1 : ¬p ∣ (1 : Int) := by
    intro hz
    have hn := Int.natAbs_dvd_natAbs.mpr hz
    have ho := Nat.eq_one_of_dvd_one hn
    have hn' : (p.natAbs : Int)=p := Int.natAbs_of_nonneg (by omega)
    omega
  by_cases hq0 : ∃ i, i<M ∧ ¬p ∣ q i
  · obtain ⟨j,hj,hpj,hmax⟩ := highest_witness (fun k => ¬p ∣ q k) M hq0
    have hF : ∀ i, d<i → p∣ f i := by intro i hi; simp [hf i (by omega)]
    have hQ : ∀ i, j<i → p∣ q i := by
      intro i hi
      by_cases hl : i<M
      · exact Classical.byContradiction (hmax i hi hl)
      · simp [hq i (by omega)]
    have hmul := top_coeff_product p f q d j hF hQ
    have hz := h (d+j)
    have hz' : monomial 0 (d+j)=0 := by unfold monomial; rw [ite_eq_right (by omega)]
    rw [hz',Int.sub_zero] at hz
    have hdiff := Int.dvd_sub hz hmul
    have heq : mul f q (d+j)-(mul f q (d+j)-f d*q j)=q j := by rw [hm,Int.one_mul]; omega
    rw [heq] at hdiff
    exact hpj hdiff
  · have hmul : p ∣ mul f q 0 := by
      apply accum_dvd
      intro i _
      have hi : p∣q (0-i) := by
        by_cases hl : 0-i<M
        · apply Classical.byContradiction
          intro hfails
          exact hq0 ⟨_,hl,hfails⟩
        · rw [hq (0-i) (by omega)]; simp
      exact Int.dvd_trans hi (Int.dvd_mul_left _ _)
    have h0 := h 0
    have hdiff := Int.dvd_sub hmul h0
    have hsame : mul f q 0-(mul f q 0-monomial 0 0) = 1 := by
      change mul f q 0-(mul f q 0-1)=1
      omega
    rw [hsame] at hdiff
    exact hp1 hdiff


theorem mul_right_scale (s : Int) (f g : Coeff) (n : Nat) :
    mul f (scale s g) n = s * mul f g n := by
  unfold mul scale
  rw [← accum_scale]
  apply accum_congr
  intro i _
  grind

theorem scale_cancel_convolution (p : Int) (f q : Coeff) (M : Nat)
    (hQ : Upper q M) (hd : ∀ n, p ∣ q n) :
    ∃ r : Coeff, Upper r M ∧ ∀ n, mul f q n = p*mul f r n := by
  let r : Coeff := fun n => q n / p
  have hr : q = scale p r := by
    funext i
    unfold scale r
    rw [Int.mul_comm, Int.ediv_mul_cancel (hd i)]
  refine ⟨r, ?_, ?_⟩
  · intro n hn
    simp [r,hQ n hn]
  · intro n
    rw [hr]
    exact mul_right_scale p f r n

/-- Integer pseudo-division leaves a remainder supported strictly below d.
    The multiplier is positive because the divisor leading coefficient is. -/
theorem pseudo_division (f : Coeff) (d : Nat) (hc : 0<f d)
    (hf : Upper f (d+1)) (M : Nat) (a : Coeff) (ha : Upper a M) :
    ∃ s : Int, ∃ q r : Coeff, 0<s ∧ Upper q M ∧ Upper r d ∧
      ∀ n, s*a n = mul f q n+r n := by
  induction M generalizing a with
  | zero =>
    refine ⟨1,fun _ => 0,a,by decide,(fun _ _ => rfl),(fun n _ => ha n (Nat.zero_le _)),?_⟩
    intro n
    simp [mul_zero]
  | succ m ih =>
    by_cases hmd : m<d
    · refine ⟨1,fun _ => 0,a,by decide,(fun _ _ => rfl),(fun n hn => ha n (by omega)),?_⟩
      intro n
      simp [mul_zero]
    · let c := f d
      let Q := scale (a m) (monomial (m-d))
      let A := sub (scale c a) (mul f Q)
      have hA : Upper A m := by
        intro n hn
        change c*a n-mul f (scale (a m) (monomial (m-d))) n=0
        rw [mul_monomial, ite_eq_left (by omega : m-d≤n)]
        by_cases he : n=m
        · subst n
          have hs : m-(m-d)=d := by omega
          rw [hs]
          unfold c
          grind
        · have h0 := ha n (by omega)
          have h1 := hf (n-(m-d)) (by omega)
          simp [h0,h1]
      obtain ⟨s,q,r,hs,hq,hr,he⟩ := ih A hA
      refine ⟨s*c,add (scale s Q) q,r,Int.mul_pos hs hc,?_ ,hr,?_⟩
      · intro n hn
        have hn' : n≠m-d := by omega
        simp [add,Q,scale,monomial,hn',hq n (by omega)]
      · intro n
        rw [mul_right_add, mul_right_scale]
        have he' := he n
        change s*(c*a n-mul f Q n)=mul f q n+r n at he'
        rw [Int.mul_sub] at he'
        rw [Int.mul_assoc]
        omega

/-- Primitive multiplication is saturated: a positive integer multiple of a
    polynomial belonging to this principal ideal implies membership itself. -/
theorem primitive_saturation (f a : Coeff) (M : Nat)
    (hprimitive : ∀ p, Prime p → ∃ i, ¬ (p : Int) ∣ f i)
    (h : ∃ s : Int, ∃ q : Coeff, 0<s ∧ Upper q M ∧ ∀ n, s*a n=mul f q n) :
    ∃ q : Coeff, Upper q M ∧ ∀ n, a n=mul f q n := by
  let P : Nat → Prop := fun k =>
    0<k ∧ ∃ q : Coeff, Upper q M ∧ ∀ n, (k : Int)*a n=mul f q n
  obtain ⟨s,q,hs,hq,he⟩ := h
  have hcast : (s.toNat : Int)=s := Int.toNat_of_nonneg (by omega)
  have hP : P s.toNat := by
    refine ⟨by omega,q,hq,?_⟩
    intro n
    rw [hcast,he]
  obtain ⟨k,⟨hk,q,hq,he⟩,hmin⟩ := least_witness P _ hP
  have hk1 : k=1 := by
    by_cases hOne : k=1
    · exact hOne
    · obtain ⟨p,hp,⟨l,hl⟩⟩ := has_prime_divisor k (by omega)
      have hpl : 1<p := hp.1
      have hlpos : 0<l := by
        by_cases h0 : l=0
        · simp [hl,h0] at hk
        · omega
      have hlt : l<k := by
        rw [hl]
        simpa using Nat.mul_lt_mul_of_pos_right hpl hlpos
      have hdiv : ∀ n, (p : Int)∣q n := by
        classical
        intro n
        apply Classical.byContradiction
        intro hneg
        obtain ⟨j,hj⟩ := nonzero_product_mod p hp f q (hprimitive p hp) ⟨n,hneg⟩
        apply hj
        rw [← he,hl,Int.natCast_mul,Int.mul_assoc]
        exact Int.dvd_mul_right _ _
      obtain ⟨r,hr,hEq⟩ := scale_cancel_convolution (p : Int) f q M hq hdiv
      apply False.elim
      apply hmin l hlt
      refine ⟨hlpos,r,hr,?_⟩
      intro n
      have hh := he n
      rw [hl,Int.natCast_mul,Int.mul_assoc,hEq] at hh
      have hp0 : (p : Int)≠0 := by omega
      have hz : (p : Int)*((l : Int)*a n-mul f r n)=0 := by
        rw [Int.mul_sub,hh,Int.sub_self]
      exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp hz).resolve_left hp0)
  refine ⟨q,hq,?_⟩
  simpa [hk1] using he


/-- The zero tests needed by the integer division argument. The eventual
    geometric instantiation must prove these laws for evaluation at a root. -/
structure ZeroTest (Z : Coeff → Prop) : Prop where
  scaleClosed : ∀ s a, Z a → Z (scale s a)
  scaleReflect : ∀ s a M, s≠0 → Upper a M → Z (scale s a) → Z a
  subClosed : ∀ a b, Z a → Z b → Z (sub a b)
  mulClosed : ∀ a b M, Z a → Upper b M → Z (mul a b)

def positiveAnnihilator (Z : Coeff → Prop) (d : Nat) (a : Coeff) : Prop :=
    0<a d ∧ Upper a (d+1) ∧ Z a

theorem positiveAnnihilator_from_nonzero {Z : Coeff → Prop} (hz : ZeroTest Z)
    (a : Coeff) (M : Nat) (hA : Upper a M) (hZ : Z a)
    (h : ∃ i, a i≠0) :
    ∃ d, d<M ∧ ∃ f, positiveAnnihilator Z d f := by
  classical
  have h' : ∃ i, i<M ∧ a i≠0 := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,by by_cases hh : i<M; exact hh; exact False.elim (hi (hA i (by omega))),hi⟩
  obtain ⟨d,hd,hnz,hu⟩ := highest_witness (fun i => a i≠0) M h'
  have hF : Upper a (d+1) := by
    intro i hi
    by_cases hh : i<M
    · exact Classical.byContradiction (hu i (by omega) hh)
    · exact hA i (by omega)
  by_cases hpos : 0<a d
  · exact ⟨d,hd,a,hpos,hF,hZ⟩
  · refine ⟨d,hd,scale (-1) a, ?_, ?_, hz.scaleClosed (-1) a hZ⟩
    · unfold scale
      omega
    · intro n hn
      simp [scale,hF n hn]

theorem min_integer_annihilator {Z : Coeff → Prop} (hz : ZeroTest Z)
    (w : Nat) (a : Coeff) (ha : positiveAnnihilator Z w a) :
    ∃ d f, positiveAnnihilator Z d f ∧
      ∀ M H, Upper H M → Z H → ∃ q, Upper q M ∧ ∀ n, H n = mul f q n := by
  classical
  obtain ⟨d,⟨f,hF⟩,hmin⟩ :=
    least_witness (fun j => ∃ f, positiveAnnihilator Z j f) w ⟨a,ha⟩
  let P : Nat → Prop := fun c => ∃ f, positiveAnnihilator Z d f ∧ f d=c
  have hfP : P (f d).toNat := ⟨f,hF,(Int.toNat_of_nonneg (by have hh := hF.1; omega)).symm⟩
  obtain ⟨c,⟨f,hF,hc⟩,hminC⟩ := least_witness P _ hfP
  have hPrim : ∀ p, Prime p → ∃ i, ¬ (p : Int)∣f i := by
    intro p hp
    by_cases hEx : ∃ i, ¬ (p : Int)∣f i
    · exact hEx
    · let g : Coeff := fun n => f n/(p : Int)
      have hpPos : 0 < (p : Int) := by have hh := hp.1; omega
      have hp0 : (p : Int)≠0 := by omega
      have hEq : f=scale (p : Int) g := by
        funext i
        have hd : (p : Int)∣f i := by
          apply Classical.byContradiction
          intro hN
          exact hEx ⟨i,hN⟩
        unfold scale g
        rw [Int.mul_comm,Int.ediv_mul_cancel hd]
      have hUp : Upper g (d+1) := by
        intro i hi
        simp [g,hF.2.1 i hi]
      have hgd : f d = (p : Int)*g d := congrFun hEq d
      have hgdpos : 0<g d := by
        have hc0 := hF.1
        by_cases h : 0<g d
        · exact h
        · have hh : (p : Int)*g d≤0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
          omega
      have hsmall : g d < f d := by
        have hp1 : (1 : Int)<(p : Int) := by exact_mod_cast hp.1
        have hh := Int.mul_lt_mul_of_pos_right hp1 hgdpos
        rw [Int.one_mul] at hh
        omega
      have hcast : ((g d).toNat : Int)=g d := Int.toNat_of_nonneg (by omega)
      have hlt : (g d).toNat<c := by omega
      apply False.elim
      apply hminC _ hlt
      refine ⟨g, ⟨hgdpos,hUp,?_⟩, hcast.symm⟩
      apply hz.scaleReflect (p : Int) g (d+1) hp0 hUp
      simpa only [← hEq] using hF.2.2
  refine ⟨d,f,hF,?_⟩
  intro M H hH hZH
  obtain ⟨s,q,r,hs,hq,hr,hrel⟩ := pseudo_division f d hF.1 hF.2.1 M H hH
  have heq : r=sub (scale s H) (mul f q) := by
    funext i
    have hh := hrel i
    unfold sub scale
    omega
  have hR : Z r := heq.symm ▸ hz.subClosed _ _ (hz.scaleClosed s H hZH)
    (hz.mulClosed f q M hF.2.2 hq)
  have hr0 : ∀ n, r n=0 := by
    intro n
    apply Classical.byContradiction
    intro hN
    obtain ⟨j,hj,hjP⟩ := positiveAnnihilator_from_nonzero hz r d hr hR ⟨n,hN⟩
    exact hmin j hj hjP
  apply primitive_saturation f H M hPrim
  exact ⟨s,q,hs,hq,fun n => by simpa only [hr0 n,Int.add_zero] using hrel n⟩


/-- For integer evaluation satisfying the stated zero tests, the minimal
    annihilator of a root of X^N-1 is monic and divides every annihilator. -/
theorem monic_annihilator {Z : Coeff → Prop} (hz : ZeroTest Z)
    (hConst : ∀ c : Int, c≠0 → ¬ Z (scale c (monomial 0)))
    (N : Nat) (hN : 0<N)
    (hRoot : Z (sub (monomial N) (monomial 0))) :
    ∃ d f g, 0<d ∧ f d=1 ∧ Upper f (d+1) ∧ Z f ∧
      d≤N ∧ g (N-d)=1 ∧ Upper g (N-d+1) ∧
      (∀ n, mul f g n = sub (monomial N) (monomial 0) n) ∧
      ∀ M H, Upper H M → Z H → ∃ q, Upper q M ∧ ∀ n, H n = mul f q n := by
  classical
  let w := sub (monomial N) (monomial 0)
  have hwN : w N=1 := by simp [w,sub,monomial, show N≠0 by omega]
  have hwU : Upper w (N+1) := by
    intro n hn
    simp [w,sub,monomial, show n≠N by omega, show n≠0 by omega]
  obtain ⟨d,f,hf,hdiv⟩ := min_integer_annihilator hz N w ⟨by omega,hwU,hRoot⟩
  have hd : 0<d := by
    by_cases h : d=0
    · subst d
      have hEq : f = scale (f 0) (monomial 0) := by
        funext n
        by_cases hn : n=0
        · subst n
          simp [scale,monomial]
        · have hzero := hf.2.1 n (by omega)
          simp [scale,monomial,hn,hzero]
      have hne : f 0≠0 := by have hh := hf.1; omega
      have hzero := hf.2.2
      rw [hEq] at hzero
      exact False.elim (hConst (f 0) hne hzero)
    · omega
  obtain ⟨g,hg,hprod⟩ := hdiv (N+1) w hwU hRoot
  have hgNZ : ∃ j, j<N+1 ∧ g j≠0 := by
    apply Classical.byContradiction
    intro hNo
    have hzero : g = fun _ => 0 := by
      funext j
      by_cases hj : j<N+1
      · exact Classical.byContradiction (fun hn => hNo ⟨j,hj,hn⟩)
      · exact hg j (by omega)
    have hAt := hprod N
    rw [hwN,hzero,mul_zero] at hAt
    omega
  obtain ⟨e,he,hgE,hmax⟩ := highest_witness (fun i => g i≠0) _ hgNZ
  have hgUp : Upper g (e+1) := by
    intro i hi
    by_cases h : i<N+1
    · exact Classical.byContradiction (hmax i (by omega) h)
    · exact hg i (by omega)
  have hTop : mul f g (d+e)=f d*g e := by
    have ht := top_coeff_product 0 f g d e
      (fun i hi => by simp [hf.2.1 i (by omega)])
      (fun i hi => by simp [hgUp i (by omega)])
    have h := Int.zero_dvd.mp ht
    omega
  have hNz : w (d+e)≠0 := by
    rw [hprod,hTop]
    exact fun h => (Int.mul_eq_zero.mp h).elim (fun hf0 => by have hh := hf.1; omega) hgE
  have hde : d+e=N := by
    by_cases h : d+e=N
    · exact h
    · apply False.elim (hNz ?_)
      unfold w sub monomial
      rw [ite_eq_right h,ite_eq_right (by omega : d+e≠0)]
      rfl
  have hLead : f d*g e=1 := by
    rw [← hTop,← hprod,hde,hwN]
  have hMonic : f d=1 := Int.eq_one_of_mul_eq_one_right (Int.le_of_lt hf.1) hLead
  have hMonicG : g e=1 := by simpa [hMonic] using hLead
  have heq : e=N-d := by omega
  refine ⟨d,f,g,hd,hMonic,hf.2.1,hf.2.2,by omega,?_,?_,?_,hdiv⟩
  · simpa only [← heq] using hMonicG
  · simpa only [← heq] using hgUp
  · intro n
    exact (hprod n).symm


/-- Pascal coefficients; integers avoid natural subtraction in the derivative. -/
def binomial : Nat → Nat → Int
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1,k+1 => binomial n k+binomial n (k+1)

theorem binomial_zero (n : Nat) : binomial n 0=1 := by
  cases n <;> rfl

theorem binomial_above (n k : Nat) (h : n<k) : binomial n k=0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      change binomial n k+binomial n (k+1)=0
      rw [ih k (by omega),ih (k+1) (by omega),Int.zero_add]

theorem binomial_top (n : Nat) : binomial n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change binomial n n+binomial n (n+1)=1
    rw [ih,binomial_above n (n+1) (by omega),Int.add_zero]

theorem binomial_weight (n k : Nat) :
    ((k+1 : Nat) : Int)*binomial (n+1) (k+1) =
      ((n+1 : Nat) : Int)*binomial n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k => simp [binomial]
  | succ n ih =>
    cases k with
    | zero =>
      have hh := ih 0
      simp only [Int.natCast_add,Int.natCast_one,Int.natCast_zero,Int.zero_add,
        Int.one_mul,binomial_zero] at hh ⊢
      rw [Int.mul_one]
      change binomial (n+1) 0+binomial (n+1) 1 = (n : Int)+1+1
      rw [binomial_zero]
      rw [Int.mul_one] at hh
      change binomial (n+1) 1 = (n : Int)+1 at hh
      omega
    | succ k =>
      have h1 := ih k
      have h2 := ih (k+1)
      change ((k+1+1 : Nat) : Int)*(binomial (n+1) (k+1)+binomial (n+1) (k+1+1)) =
        ((n+1+1 : Nat) : Int)*binomial (n+1) (k+1)
      simp only [Int.natCast_add,Int.natCast_one] at *
      have hRec : binomial (n+1) (k+1)=binomial n k+binomial n (k+1) := rfl
      grind

/-- The coefficients between the two pure powers vanish modulo a prime. -/
theorem binomial_mixed_dvd (p k : Nat) (hp : Prime p) (hk : 0<k) (hkp : k<p) :
    (p : Int) ∣ binomial p k := by
  classical
  have hpk : ¬ (p : Int) ∣ (k : Int) := by
    intro h
    have hD := Int.natCast_dvd_natCast.mp h
    have hh := Nat.le_of_dvd hk hD
    omega
  apply Classical.byContradiction
  intro hn
  have hh := noZeroDivisorsMod hp hpk hn
  apply hh
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  rw [hi,hj,binomial_weight]
  exact Int.dvd_mul_right _ _


def tail (f : Coeff) : Coeff := fun i => f (i+1)

def shift (f : Coeff) : Coeff
  | 0 => 0
  | n+1 => f n

theorem accum_append (xs ys : List Nat) (f : Nat → Int) :
    accum (xs++ys) f = accum xs f + accum ys f := by
  simp [accum,List.sum_append]

theorem mul_head (f g : Coeff) (n : Nat) :
    mul f g (n+1) = f 0*g (n+1) + mul (tail f) g n := by
  unfold mul
  rw [List.range_succ_eq_map]
  simp only [accum,List.map_cons,List.map_map,Function.comp_def,List.sum_cons,
    Nat.sub_zero,tail,Nat.succ_sub_succ_eq_sub]

theorem mul_last (f g : Coeff) (n : Nat) :
    mul f g (n+1) = f (n+1)*g 0 + mul f (tail g) n := by
  unfold mul
  rw [List.range_succ,accum_append]
  have h : accum (List.range (n+1)) (fun i => f i*g (n+1-i)) =
      accum (List.range (n+1)) (fun i => f i*tail g (n-i)) := by
    apply accum_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    unfold tail
    congr 2
    omega
  rw [h]
  simp [accum,Int.add_comm]

theorem mul_at_zero (f g : Coeff) : mul f g 0=f 0*g 0 := by
  simp [mul,accum,List.range_succ]

theorem mul_comm_coeff (f g : Coeff) (n : Nat) : mul f g n = mul g f n := by
  induction n generalizing f g with
  | zero => simp [mul_at_zero,Int.mul_comm]
  | succ n ih =>
    rw [mul_head,mul_last,ih (tail f) g,Int.mul_comm (f 0)]

theorem mul_commute (f g : Coeff) : mul f g = mul g f := by
  funext n
  exact mul_comm_coeff f g n

theorem mul_left_add (f g h : Coeff) (n : Nat) :
    mul (add f g) h n = mul f h n + mul g h n := by
  simp only [mul,add,Int.add_mul]
  exact accum_add _ _ _

theorem tail_mul (f g : Coeff) :
    tail (mul f g) = add (scale (f 0) (tail g)) (mul (tail f) g) := by
  funext n
  exact mul_head f g n

theorem mul_assoc_coeff (f g h : Coeff) (n : Nat) :
    mul (mul f g) h n = mul f (mul g h) n := by
  induction n generalizing f g h with
  | zero => simp [mul_at_zero,Int.mul_assoc]
  | succ n ih =>
    rw [mul_head (mul f g),mul_at_zero,tail_mul,mul_left_add,mul_left_scale,
      ih (tail f) g h,mul_head f,mul_head g]
    grind

theorem mul_associate (f g h : Coeff) : mul (mul f g) h = mul f (mul g h) := by
  funext n
  exact mul_assoc_coeff f g h n

theorem mul_shift (f g : Coeff) :
    mul f g=add (scale (f 0) g) (shift (mul (tail f) g)) := by
  funext n
  cases n with
  | zero => simp [mul_at_zero,add,scale,shift]
  | succ n => exact mul_head f g n

theorem upper_mul (f g : Coeff) (F G : Nat) (hf : Upper f F) (hg : Upper g G) :
    Upper (mul f g) (F+G) := by
  intro n hn
  unfold mul
  rw [accum_congr _ _ (fun _ => 0)]
  · exact accum_zero _
  · intro i hi
    have hn' := List.mem_range.mp hi
    by_cases h : F≤i
    · simp [hf i h]
    · simp [hg (n-i) (by omega)]


section Evaluation

variable {A : Type} [Lean.Grind.CommRing A]
attribute [local instance] Lean.Grind.Ring.intCast

def horner (x : A) (f : Coeff) : Nat → A
  | 0 => 0
  | n+1 => (f 0 : A)+x*horner x (tail f) n

theorem tail_add (f g : Coeff) : tail (add f g) = add (tail f) (tail g) := rfl
theorem tail_sub (f g : Coeff) : tail (sub f g) = sub (tail f) (tail g) := rfl
theorem tail_scale (s : Int) (f : Coeff) : tail (scale s f) = scale s (tail f) := rfl

theorem horner_add (x : A) (f g : Coeff) (B : Nat) :
    horner x (add f g) B=horner x f B+horner x g B := by
  induction B generalizing f g with
  | zero => simp [horner, Lean.Grind.Semiring.add_zero]
  | succ n ih =>
    simp only [horner,tail_add,ih,add,Lean.Grind.Ring.intCast_add]
    grind

theorem horner_sub (x : A) (f g : Coeff) (B : Nat) :
    horner x (sub f g) B=horner x f B-horner x g B := by
  induction B generalizing f g with
  | zero => simp only [horner]; grind
  | succ n ih =>
    simp only [horner,tail_sub,ih,sub,Lean.Grind.Ring.intCast_sub]
    grind

theorem horner_scale (x : A) (s : Int) (f : Coeff) (B : Nat) :
    horner x (scale s f) B=(s : A)*horner x f B := by
  induction B generalizing f with
  | zero => simp [horner, Lean.Grind.Semiring.mul_zero]
  | succ n ih =>
    simp only [horner,tail_scale,ih,scale,Lean.Grind.Ring.intCast_mul]
    grind

theorem horner_shift (x : A) (f : Coeff) (B : Nat) :
    horner x (shift f) (B+1)=x*horner x f B := by
  have h : tail (shift f)=f := rfl
  simp only [horner,shift,h,Lean.Grind.Ring.intCast_zero]
  grind

theorem horner_zero (x : A) (B : Nat) : horner x (fun _ => 0) B=0 := by
  induction B with
  | zero => rfl
  | succ B ih =>
    change ((0 : Int) : A)+x*horner x (fun _ => 0) B=0
    rw [ih,Lean.Grind.Ring.intCast_zero]
    grind

theorem upper_tail (f : Coeff) (B : Nat) (h : Upper f (B+1)) : Upper (tail f) B :=
  fun i hi => h (i+1) (by omega)

theorem horner_pad (x : A) (f : Coeff) (B C : Nat) (hB : Upper f B) (hle : B≤C) :
    horner x f C=horner x f B := by
  induction B generalizing f C with
  | zero =>
    have h : f=fun _ => 0 := funext fun i => hB i (Nat.zero_le _)
    rw [h,horner_zero]
    rfl
  | succ B ih =>
    cases C with
    | zero => omega
    | succ C =>
      simp only [horner]
      rw [ih (tail f) C (upper_tail f B hB) (by omega)]

theorem horner_mul (x : A) (f g : Coeff) (F G : Nat)
    (hf : Upper f F) (hg : Upper g G) :
    horner x (mul f g) (F+G)=horner x f F*horner x g G := by
  induction F generalizing f with
  | zero =>
    have h : f=fun _ => 0 := funext fun i => hf i (Nat.zero_le _)
    have hm : mul f g=fun _ => 0 := by
      rw [h,mul_commute]
      funext i
      exact mul_zero g i
    rw [hm,horner_zero]
    change 0 = (0 : A)*horner x g G
    grind
  | succ F ih =>
    rw [mul_shift, Nat.succ_add, horner_add, horner_scale,horner_shift,
      ih (tail f) (upper_tail f F hf),
      horner_pad x g G (F+G+1) hg (by omega)]
    simp only [horner]
    grind

def ZeroAt (x : A) (f : Coeff) : Prop :=
  ∃ B, Upper f B ∧ horner x f B=0

theorem upper_scale (f : Coeff) (B : Nat) (h : Upper f B) (s : Int) :
    Upper (scale s f) B := by
  intro i hi
  simp [scale,h i hi]

theorem upper_sub (f g : Coeff) (B C : Nat) (hf : Upper f B) (hg : Upper g C) :
    Upper (sub f g) (max B C) := by
  intro i hi
  simp [sub,hf i (by omega),hg i (by omega)]

theorem horner_zeroTest (x : A)
    (hInt : ∀ c : Int, c≠0 → (c : A)≠0)
    (hDomain : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    ZeroTest (ZeroAt x) := by
  constructor
  · intro s f hf
    obtain ⟨B,hB,hZ⟩ := hf
    refine ⟨B,upper_scale f B hB s,?_⟩
    rw [horner_scale,hZ,Lean.Grind.Semiring.mul_zero]
  · intro s f M hs hM hf
    obtain ⟨B,hB,hZ⟩ := hf
    let C := max B M
    have hc : horner x (scale s f) C=0 := by
      rw [horner_pad x _ B C hB (Nat.le_max_left _ _),hZ]
    rw [horner_scale,horner_pad x f M C hM (Nat.le_max_right _ _)] at hc
    exact ⟨M,hM,(hDomain _ _ hc).resolve_left (hInt s hs)⟩
  · intro f g hf hg
    obtain ⟨B,hB,hF⟩ := hf
    obtain ⟨C,hC,hG⟩ := hg
    refine ⟨max B C,upper_sub f g B C hB hC,?_⟩
    rw [horner_sub,horner_pad x f B _ hB (Nat.le_max_left _ _),
      horner_pad x g C _ hC (Nat.le_max_right _ _),hF,hG]
    grind
  · intro f g C hf hC
    obtain ⟨B,hB,hF⟩ := hf
    refine ⟨B+C, upper_mul f g B C hB hC,?_⟩
    rw [horner_mul x f g B C hB hC,hF,Lean.Grind.Semiring.zero_mul]

theorem upper_monomial (n : Nat) : Upper (monomial n) (n+1) := by
  intro i hi
  simp [monomial,show i≠n by omega]

theorem monomial_succ (n : Nat) : monomial (n+1) = shift (monomial n) := by
  funext i
  cases i with
  | zero => simp [monomial,shift]
  | succ i => simp [monomial,shift]

theorem horner_monomial (x : A) (n : Nat) : horner x (monomial n) (n+1)=x^n := by
  induction n with
  | zero =>
    simp only [horner,monomial,
      Lean.Grind.Semiring.pow_zero]
    grind
  | succ n ih =>
    rw [monomial_succ,horner_shift,ih,Lean.Grind.Semiring.pow_succ,
      Lean.Grind.CommSemiring.mul_comm]

theorem no_nonzero_constant (x : A) (hInt : ∀ c : Int, c≠0 → (c : A)≠0) :
    ∀ c : Int, c≠0 → ¬ ZeroAt x (scale c (monomial 0)) := by
  intro c hc h
  obtain ⟨B,hB,hZ⟩ := h
  let C := max B 1
  have h1 : horner x (scale c (monomial 0)) C=0 := by
    rw [horner_pad x _ B C hB (Nat.le_max_left _ _),hZ]
  rw [horner_scale,horner_pad x _ 1 C (upper_monomial 0) (Nat.le_max_right _ _),
    horner_monomial,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.mul_one] at h1
  exact hInt c hc h1

theorem root_zero_test (x : A) (N : Nat) (hx : x^N=1) :
    ZeroAt x (sub (monomial N) (monomial 0)) := by
  refine ⟨N+1,?_ ,?_⟩
  · intro i hi
    simp [sub,upper_monomial N i hi,upper_monomial 0 i (by omega)]
  · rw [horner_sub,horner_monomial,horner_pad x _ 1 (N+1) (upper_monomial 0) (by omega),
      horner_monomial,hx,Lean.Grind.Semiring.pow_zero]
    grind

theorem root_monic_annihilator (x : A) (N : Nat) (hN : 0<N) (hx : x^N=1)
    (hInt : ∀ c : Int, c≠0 → (c : A)≠0)
    (hDomain : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    ∃ d f g, 0<d ∧ f d=1 ∧ Upper f (d+1) ∧ ZeroAt x f ∧
      d≤N ∧ g (N-d)=1 ∧ Upper g (N-d+1) ∧
      (∀ n, mul f g n = sub (monomial N) (monomial 0) n) ∧
      ∀ M H, Upper H M → ZeroAt x H →
        ∃ q, Upper q M ∧ ∀ n, H n=mul f q n :=
  monic_annihilator (horner_zeroTest x hInt hDomain) (no_nonzero_constant x hInt)
    N hN (root_zero_test x N hx)


def shiftBy : Nat → Coeff → Coeff
  | 0, f => f
  | n+1, f => shift (shiftBy n f)

theorem shiftBy_apply (p : Nat) (f : Coeff) (i : Nat) :
    shiftBy p f i = if p≤i then f (i-p) else 0 := by
  induction p generalizing i with
  | zero => simp [shiftBy]
  | succ p ih =>
    cases i with
    | zero => simp [shiftBy,shift]
    | succ i =>
      change shiftBy p f i = if p+1≤i+1 then f ((i+1)-(p+1)) else 0
      rw [ih]
      simp

def substitutePower (p : Nat) (f : Coeff) : Coeff :=
  fun i => if p∣i then f (i/p) else 0

theorem upper_substitute (p B : Nat) (hp : 0<p) (f : Coeff) (hf : Upper f B) :
    Upper (substitutePower p f) (p*B) := by
  intro i hi
  have hdiv : B≤i/p := (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using hi)
  simp [substitutePower,hf _ hdiv]

theorem substitute_head (p : Nat) (hp : 0<p) (f : Coeff) :
    substitutePower p f =
      add (scale (f 0) (monomial 0)) (shiftBy p (substitutePower p (tail f))) := by
  funext i
  unfold add
  rw [shiftBy_apply]
  by_cases hz : i=0
  · subst i
    simp [substitutePower,scale,monomial,show ¬ p≤0 by omega]
  · by_cases h : p≤i
    · have hi : i-p+p=i := by omega
      have hd : p∣i-p ↔ p∣i := Nat.dvd_sub_iff_left h (Nat.dvd_refl p)
      have hq : (i-p)/p+1=i/p := by rw [←Nat.add_div_right (i-p) hp,hi]
      simp [substitutePower,scale,monomial,hz,h,hd,tail,hq]
    · have hn : ¬ p∣i := fun hdiv => h (Nat.le_of_dvd (by omega) hdiv)
      simp [substitutePower,scale,monomial,hz,h,hn]

theorem horner_shiftBy (x : A) (p B : Nat) (f : Coeff) :
    horner x (shiftBy p f) (B+p)=x^p*horner x f B := by
  induction p with
  | zero => simp [shiftBy,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]
  | succ p ih =>
    rw [show B+(p+1)=B+p+1 by omega]
    change horner x (shift (shiftBy p f)) (B+p+1)=_
    rw [horner_shift,ih,Lean.Grind.Semiring.pow_succ]
    grind

theorem horner_substitute_power (x : A) (p B : Nat) (hp : 0<p) (f : Coeff)
    (hf : Upper f B) :
    horner x (substitutePower p f) (p*B)=horner (x^p) f B := by
  induction B generalizing f with
  | zero => simp [horner]
  | succ B ih =>
    rw [Nat.mul_succ,substitute_head p hp f,horner_add,horner_scale,
      horner_shiftBy,ih (tail f) (upper_tail f B hf),
      horner_pad x _ 1 (p*B+p) (upper_monomial 0) (by omega),
      horner_monomial,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.mul_one]
    rfl

theorem zero_substitute_power (x : A) (p : Nat) (hp : 0<p) (f : Coeff)
    (hz : ZeroAt (x^p) f) : ZeroAt x (substitutePower p f) := by
  obtain ⟨B,hB,hZ⟩ := hz
  refine ⟨p*B,upper_substitute p B hp f hB,?_⟩
  rw [horner_substitute_power x p B hp f hB,hZ]

end Evaluation

end PrimitivePolynomial
