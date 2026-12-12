import Std

namespace A401089.OrderedCircle

open Lean.Grind Std

section Algebra
variable {R : Type} [CommRing R]

def normSq (x y : R) : R := x*x+y*y
def mix (s a b : R) : R := (1-s)*a+s*b

theorem norm_mul (a b c d : R) :
    normSq (a*c-b*d) (a*d+b*c) = normSq a b * normSq c d := by
  simp only [normSq]
  grind

theorem half_step (a b c d : R) :
    ((a*c-b*d) - (a*c+b*d)) = -(2:R)*b*d := by
  grind

theorem norm_mix (s a b c d : R) :
    normSq (mix s a c) (mix s b d) =
      mix s (normSq a b) (normSq c d) - s*(1-s)*normSq (a-c) (b-d) := by
  simp only [normSq, mix]
  grind

theorem circle_param_identity (t : R) :
    normSq (1-t*t) (2*t) = (1+t*t)*(1+t*t) := by
  simp only [normSq]
  grind


def cmul (p q : R × R) : R × R :=
  (p.1*q.1-p.2*q.2, p.1*q.2+p.2*q.1)
def cconj (p : R × R) : R × R := (p.1,-p.2)


theorem cmul_assoc (p q r : R × R) :
    cmul (cmul p q) r = cmul p (cmul q r) := by
  apply Prod.ext <;> simp only [cmul] <;> grind

theorem cmul_one (p : R × R) : cmul p (1,0) = p := by
  apply Prod.ext <;> simp only [cmul] <;> grind

theorem one_cmul (p : R × R) : cmul (1,0) p = p := by
  apply Prod.ext <;> simp only [cmul] <;> grind

def cpow (p : R × R) : Nat → R × R
  | 0 => (1,0)
  | n+1 => cmul (cpow p n) p

theorem cpow_add (p : R × R) (a b : Nat) :
    cpow p (a+b) = cmul (cpow p a) (cpow p b) := by
  induction b with
  | zero => change _ = cmul _ (1,0); rw [cmul_one, Nat.add_zero]
  | succ b ih =>
    rw [Nat.add_succ]
    change cmul (cpow p (a+b)) p = cmul (cpow p a) (cmul (cpow p b) p)
    rw [ih, cmul_assoc]

theorem cpow_unit (p : R × R) (n : Nat) (h : normSq p.1 p.2 = 1) :
    normSq (cpow p n).1 (cpow p n).2 = 1 := by
  induction n with
  | zero => simp only [cpow, normSq]; grind
  | succ n ih =>
    change normSq _ _ = 1
    simp only [cpow, cmul]
    rw [norm_mul, ih, h]
    grind

theorem unit_phase_conj (P : Int → R × R)
    (h0 : P 0 = (1,0))
    (hadd : ∀ a b, P (a+b) = cmul (P a) (P b))
    (hunit : ∀ a, normSq (P a).1 (P a).2 = 1)
    (a : Int) : P (-a) = cconj (P a) := by
  have h := hadd a (-a)
  have hi : a + -a = 0 := by omega
  rw [hi, h0] at h
  have hr := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  have hu := hunit a
  simp only [cmul, normSq] at hr hs hu
  apply Prod.ext
  · change (P (-a)).1 = (P a).1
    have step : (P a).1*(1:R) + (P a).2*(0:R) = (P (-a)).1 := by
      rw [hr, hs]
      grind
    grind
  · change (P (-a)).2 = -(P a).2
    have step : (P a).1*(0:R) - (P a).2*(1:R) = (P (-a)).2 := by
      rw [hr, hs]
      grind
    grind

theorem unit_phase_factor (P : Int → R × R)
    (hadd : ∀ a b, P (a+b) = cmul (P a) (P b))
    (hconj : ∀ a, P (-a) = cconj (P a))
    (j e : Int) :
    (P (j+j)).1-(P (e+e)).1 =
      -(2:R)*((P (j+e)).2*(P (j-e)).2) := by
  have hj : j+j = (j+e)+(j-e) := by omega
  have he : e+e = (j+e)+(-(j-e)) := by omega
  conv => lhs; rw [hj, he, hadd (j+e) (j-e), hadd (j+e) (-(j-e)), hconj]
  simp only [cmul, cconj]
  grind

end Algebra

section Ordered
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

open OrderedRing Field.IsOrdered

theorem norm_nonneg (x y : R) : 0 ≤ normSq x y := by
  have hx : 0 ≤ x*x := by simpa [Semiring.pow_two] using (sq_nonneg (a := x))
  have hy : 0 ≤ y*y := by simpa [Semiring.pow_two] using (sq_nonneg (a := y))
  unfold normSq
  grind

theorem chord_in_disk (s a b c d : R) (hs : 0 ≤ s) (ht : s ≤ 1)
    (ha : normSq a b = 1) (hb : normSq c d = 1) :
    normSq (mix s a c) (mix s b d) ≤ 1 := by
  have hprod := mul_nonneg (mul_nonneg hs (show 0 ≤ 1-s by grind))
    (norm_nonneg (a-c) (b-d))
  rw [norm_mix, ha, hb]
  simp only [mix]
  grind

theorem disk_cut (x y e : R) (he : 0 ≤ e)
    (h : normSq x y ≤ 1) (hb : normSq x e = 1) :
    -e ≤ y ∧ y ≤ e := by
  unfold normSq at *
  have hy : y*y ≤ e*e := by grind
  constructor
  · by_cases hgoal : -e ≤ y
    · exact hgoal
    have hn : y < -e := by grind
    have h1 : 0 < -y-e := by grind
    have h2 : 0 < -y+e := by grind
    have hp := mul_pos h1 h2
    grind
  · by_cases hgoal : y ≤ e
    · exact hgoal
    have hn : e < y := by grind
    have h1 : 0 < y-e := by grind
    have h2 : 0 < y+e := by grind
    have hp := mul_pos h1 h2
    grind


def rationalParam (t : R) : R × R :=
  ((1-t*t)*(1+t*t)⁻¹, (2*t)*(1+t*t)⁻¹)

theorem param_denom (t : R) : 0 < 1+t*t := by
  have ht : 0 ≤ t*t := by simpa [Semiring.pow_two] using (sq_nonneg (a := t))
  grind

theorem param_unit (t : R) : normSq (rationalParam t).1 (rationalParam t).2 = 1 := by
  have hadj := circle_param_identity t
  have hc : (1+t*t)*(1+t*t)⁻¹ = 1 := Field.mul_inv_cancel (by have := param_denom t; grind)
  unfold rationalParam normSq at *
  have expand : ((1-t*t)*(1+t*t)⁻¹)*((1-t*t)*(1+t*t)⁻¹)
      + ((2*t)*(1+t*t)⁻¹)*((2*t)*(1+t*t)⁻¹)
      = ((1-t*t)*(1-t*t)+(2*t)*(2*t))*((1+t*t)⁻¹*(1+t*t)⁻¹) := by grind
  rw [expand, hadj]
  grind

theorem param_positive (t : R) (h : 0 < t) : 0 < (rationalParam t).2 := by
  exact mul_pos (by grind) (inv_pos_iff.mpr (param_denom t))

theorem unit_real_cases (p : R × R) (hu : normSq p.1 p.2 = 1) (hi : p.2 = 0) :
    p = (1,0) ∨ p = (-1,0) := by
  have hf : (p.1-1)*(p.1+1) = 0 := by unfold normSq at hu; grind
  have hh : p.1-1 = 0 ∨ p.1+1 = 0 := by grind
  rcases hh with h|h
  · left
    apply Prod.ext
    · change p.1 = 1; grind
    · exact hi
  · right
    apply Prod.ext
    · change p.1 = -1; grind
    · exact hi


theorem next_power_negative (p : R × R) (k : Nat)
    (h : cpow p k = (-1,0)) (hp : 0 < p.2) :
    (cpow p (k+1)).2 < 0 := by
  change (cmul (cpow p k) p).2 < 0
  rw [h]
  simp only [cmul]
  grind

theorem first_real_power_is_half_turn (p : R × R) (k : Nat)
    (hunit : normSq p.1 p.2 = 1) (hzero : (cpow p (k+1)).2 = 0)
    (hp : 0 < p.2) (hk : 0 < (cpow p k).2) :
    cpow p (k+1) = (-1,0) := by
  rcases unit_real_cases (cpow p (k+1)) (cpow_unit p (k+1) hunit) hzero with hh | hh
  · change cmul (cpow p k) p = (1,0) at hh
    have hre := congrArg Prod.fst hh
    have him := congrArg Prod.snd hh
    simp only [cmul] at hre him
    unfold normSq at hunit
    have hconj : (cpow p k).2 = -p.2 := by
      calc
        (cpow p k).2 = (cpow p k).2*(p.1*p.1+p.2*p.2) := by rw [hunit]; grind
        _ = p.1*((cpow p k).1*p.2+(cpow p k).2*p.1)
            - p.2*((cpow p k).1*p.1-(cpow p k).2*p.2) := by grind
        _ = -p.2 := by rw [hre,him]; grind
    exfalso
    grind
  · exact hh

theorem param_first_real_power (t : R) (k : Nat) (ht : 0 < t)
    (hz : (cpow (rationalParam t) (k+1)).2 = 0)
    (hp : 0 < (cpow (rationalParam t) k).2) :
    cpow (rationalParam t) (k+1) = (-1,0) :=
  first_real_power_is_half_turn _ _ (param_unit t) hz (param_positive t ht) hp

theorem mix_at_level (a c x : R) (ha : a ≤ x) (hc : x ≤ c) :
    ∃ s : R, 0 ≤ s ∧ s ≤ 1 ∧ mix s a c = x := by
  by_cases he : a = c
  · have hx : a = x := by grind
    refine ⟨0, by grind, by grind, ?_⟩
    unfold mix
    grind
  · have hp : 0 < c-a := by grind
    let s := (x-a)*(c-a)⁻¹
    have hs : 0 ≤ s := mul_nonneg (by grind) (inv_nonneg_iff.mpr (by grind))
    have ht : s ≤ 1 := by
      by_cases h : s ≤ 1
      · exact h
      have hlt : 1 < s := by grind
      have contra := (lt_mul_inv_iff_mul_lt (1:R) (x-a) hp).mp hlt
      grind
    have hcancel : (c-a) * (c-a)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    have hprod : s * (c-a) = x-a := by
      dsimp [s]
      grind
    refine ⟨s, hs, ht, ?_⟩
    unfold mix
    grind


omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mix_reverse (s a b : R) : mix (1-s) a b = mix s b a := by
  unfold mix
  grind

theorem mix_in_interval (s a b : R) (hs : 0 ≤ s) (ht : s ≤ 1)
    (hab : a ≤ b) : a ≤ mix s a b ∧ mix s a b ≤ b := by
  have h1 := mul_nonneg hs (show 0 ≤ b-a by grind)
  have h2 := mul_nonneg (show 0 ≤ 1-s by grind) (show 0 ≤ b-a by grind)
  unfold mix
  grind

theorem mix_between (a b x : R) :
    (∃ s : R, 0 ≤ s ∧ s ≤ 1 ∧ mix s a b = x) ↔
      (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a) := by
  constructor
  · rintro ⟨s, hs, ht, rfl⟩
    by_cases hab : a ≤ b
    · exact Or.inl (mix_in_interval s a b hs ht hab)
    · right
      rw [← mix_reverse s b a]
      exact mix_in_interval _ _ _ (by grind) (by grind) (by grind)
  · intro h
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact mix_at_level a b x ha hb
    · obtain ⟨s,hs,ht,hx⟩ := mix_at_level b a x ha hb
      exact ⟨1-s, by grind, by grind, by rwa [mix_reverse]⟩

/-- A segment with endpoints on the circle meets the vertical chord if and
only if its endpoint abscissas straddle the chord line, including equality. -/
theorem chord_crossing (a b c d x e : R) (he : 0 ≤ e)
    (ha : normSq a b = 1) (hb : normSq c d = 1)
    (he' : normSq x e = 1) :
    (∃ s t : R, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      mix s a c = mix t x x ∧ mix s b d = mix t (-e) e) ↔
      (a ≤ x ∧ x ≤ c) ∨ (c ≤ x ∧ x ≤ a) := by
  have stay (t : R) : mix t x x = x := by unfold mix; grind
  constructor
  · rintro ⟨s,t,hs,ht,_,_,hx,_⟩
    exact (mix_between a c x).mp ⟨s, hs, ht, hx.trans (stay t)⟩
  · intro h
    obtain ⟨s,hs,ht,hx⟩ := (mix_between a c x).mpr h
    have hd := chord_in_disk s a b c d hs ht ha hb
    rw [hx] at hd
    have hcut := disk_cut x (mix s b d) e he hd he'
    obtain ⟨t,ht1,ht2,hy⟩ := mix_at_level _ _ _ hcut.1 hcut.2
    exact ⟨s,t,hs,ht,ht1,ht2,hx.trans (stay t).symm,hy.symm⟩

/-- Assume the ordered semicircle sign pattern, with the negative
exponents supplied by conjugation. The sign classifier then has no
trigonometric hypotheses. -/
theorem side_classify (N e j : Int) (C S : Int → R)
    (he : 0 < e) (h2e : e+e < N) (hj : 0 ≤ j) (hjN : j < N)
    (hSpos : ∀ k, 0 < k → k < N → 0 < S k)
    (hSneg : ∀ k, ( -N < k ∧ k < 0) ∨ (N < k ∧ k < N+N) → S k < 0)
    (_hzer : S 0 = 0) (hN : S N = 0)
    (hfactor : C j - C e = -(2:R) * (S (j+e) * S (j-e))) :
    (C e < C j ↔ j < e ∨ N-e < j) ∧
    (C e = C j ↔ j = e ∨ j = N-e) ∧
    (C j < C e ↔ e < j ∧ j < N-e) := by
  have hn2 : (-(2:R)) < 0 := by grind
  have one : ¬ N-e < e := by omega
  have zero1 : j = e → C e = C j := by
    intro h
    have h' : j-e = 0 := by omega
    rw [h', _hzer] at hfactor
    grind
  have zero2 : j = N-e → C e = C j := by
    intro h
    have h' : j+e = N := by omega
    rw [h', hN] at hfactor
    grind
  by_cases hje : j < e
  · have hp := hSpos (j+e) (by omega) (by omega)
    have hn := hSneg (j-e) (Or.inl ⟨by omega,by omega⟩)
    have hd := mul_pos_of_neg_of_neg hn2 (mul_neg_of_pos_of_neg hp hn)
    have hs : C e < C j := by grind
    have u : j ≠ e := by omega
    have v : j ≠ N-e := by omega
    have w : ¬ e < j := by omega
    simp [hs, hje, u, v, w, (show C e ≠ C j by grind), (show ¬ C j < C e by grind)]
  · by_cases eq : j = e
    · have z := zero1 eq
      rw [z]
      simp [eq,one] <;> grind
    · by_cases hmid : j < N-e
      · have hp := hSpos (j+e) (by omega) (by omega)
        have hq := hSpos (j-e) (by omega) (by omega)
        have hd := mul_neg_of_neg_of_pos hn2 (mul_pos hp hq)
        have hs : C j < C e := by grind
        have u : ¬ N-e < j := by omega
        have v : j ≠ N-e := by omega
        have w : e < j := by omega
        simp [hs, hmid, hje, eq,u,v,w,(show C e ≠ C j by grind),
          (show ¬ C e < C j by grind)]
      · by_cases eq' : j = N-e
        · have z := zero2 eq'
          rw [z]
          simp [eq',one] <;> grind
        · have hn := hSneg (j+e) (Or.inr ⟨by omega,by omega⟩)
          have hp := hSpos (j-e) (by omega) (by omega)
          have hd := mul_pos_of_neg_of_neg hn2 (mul_neg_of_neg_of_pos hn hp)
          have hs : C e < C j := by grind
          have u : N-e < j := by omega
          simp [hs,hje,eq,eq',u,hmid,(show C e ≠ C j by grind),
            (show ¬ C j < C e by grind)]


theorem ordered_unit_phase (P : Int → R × R) (N e j : Int)
    (h0 : P 0 = (1,0)) (hN : P N = (-1,0))
    (hadd : ∀ a b, P (a+b) = cmul (P a) (P b))
    (hunit : ∀ a, normSq (P a).1 (P a).2 = 1)
    (hpos : ∀ k, 0 < k → k < N → 0 < (P k).2)
    (he : 0 < e) (h2e : e+e < N) (hj : 0 ≤ j) (hjN : j < N) :
    let x (k : Int) := (P (k+k)).1
    (x e < x j ↔ j < e ∨ N-e < j) ∧
    (x e = x j ↔ j = e ∨ j = N-e) ∧
    (x j < x e ↔ e < j ∧ j < N-e) := by
  dsimp only
  have hconj := unit_phase_conj P h0 hadd hunit
  refine side_classify N e j (fun k => (P (k+k)).1) (fun k => (P k).2)
    he h2e hj hjN hpos ?_ (congrArg Prod.snd h0) (congrArg Prod.snd hN)
    (unit_phase_factor P hadd hconj j e)
  intro k hk
  rcases hk with ⟨hk1,hk2⟩ | ⟨hk1,hk2⟩
  · have hn : -(-k) = k := by omega
    have h := hconj (-k)
    rw [hn] at h
    rw [h]
    have hp := hpos (-k) (by omega) (by omega)
    change -(P (-k)).2 < 0
    grind
  · have hn : k = N+(k-N) := by omega
    have h : P k = cmul (P N) (P (k-N)) := by
      conv => lhs; rw [hn, hadd]
    rw [h,hN]
    have hp := hpos (k-N) (by omega) (by omega)
    change (-1:R)*(P (k-N)).2+(0:R)*(P (k-N)).1 < 0
    grind


/-- Exact adjacent chord intersection for vertices sampled from an
abstract ordered circle phase. All lengths are integer arc offsets. -/
theorem adjacent_chords (P : Int → R × R) (N t e f : Int)
    (h0 : P 0 = (1,0)) (hN : P N = (-1,0))
    (hadd : ∀ a b, P (a+b) = cmul (P a) (P b))
    (hunit : ∀ a, normSq (P a).1 (P a).2 = 1)
    (hpos : ∀ k, 0 < k → k < N → 0 < (P k).2)
    (ht : 0 < t) (he : 0 < e) (hf : 0 < f)
    (htN : t+t < N) (heN : e+e < N) (hfN : f+f < N) :
    let z (k : Int) := P (k+k)
    let a := z (t-f)
    let b := z (t+f)
    let c := z e
    (∃ s u : R, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ u ∧ u ≤ 1 ∧
      mix s a.1 b.1 = mix u c.1 c.1 ∧
      mix s a.2 b.2 = mix u (-c.2) c.2) ↔
    (e-f ≤ t ∧ f-e ≤ t ∧ t ≤ e+f ∧ e+f ≤ N-t) := by
  dsimp only
  let x (k : Int) := (P (k+k)).1
  have hc := chord_crossing (P (t-f+(t-f))).1 (P (t-f+(t-f))).2
    (P (t+f+(t+f))).1 (P (t+f+(t+f))).2
    (P (e+e)).1 (P (e+e)).2
    (Preorder.le_of_lt (hpos (e+e) (by omega) heN))
    (hunit _) (hunit _) (hunit _)
  rw [hc]
  change ((x (t-f) ≤ x e ∧ x e ≤ x (t+f)) ∨
      (x (t+f) ≤ x e ∧ x e ≤ x (t-f))) ↔ _
  have shift (k : Int) : x (k+N) = x k := by
    have hid : k+N+(k+N) = (k+k)+(N+N) := by omega
    have hh : P (N+N) = (1,0) := by
      rw [hadd, hN]
      apply Prod.ext <;> simp only [cmul] <;> grind
    dsimp only [x]
    rw [hid, hadd, hh]
    simp only [cmul]
    grind
  have unlift (j : Int) (hj0 : 0 ≤ j) (hjN : j < N) :
      (x e ≤ x j ↔ j ≤ e ∨ N-e ≤ j) ∧
      (x j ≤ x e ↔ e ≤ j ∧ j ≤ N-e) := by
    have ss := ordered_unit_phase P N e j h0 hN hadd hunit hpos he heN hj0 hjN
    change (x e < x j ↔ _) ∧ (x e = x j ↔ _) ∧ (x j < x e ↔ _) at ss
    constructor
    · rw [PartialOrder.le_iff_lt_or_eq, ss.1, ss.2.1]
      omega
    · rw [PartialOrder.le_iff_lt_or_eq, eq_comm (a := x j), ss.2.1, ss.2.2]
      omega
  have right := unlift (t+f) (by omega) (by omega)
  have left : (x e ≤ x (t-f) ↔ -e ≤ t-f ∧ t-f ≤ e) ∧
      (x (t-f) ≤ x e ↔ t-f ≤ -e ∨ e ≤ t-f) := by
    by_cases h : 0 ≤ t-f
    · have h1 := unlift (t-f) h (by omega)
      rw [h1.1,h1.2]
      omega
    · have h1 := unlift (t-f+N) (by omega) (by omega)
      rw [shift] at h1
      rw [h1.1,h1.2]
      omega
  rw [left.1,left.2,right.1,right.2]
  omega

end Ordered
end A401089.OrderedCircle
