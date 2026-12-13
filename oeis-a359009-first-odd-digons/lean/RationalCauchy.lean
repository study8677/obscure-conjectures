import Std

namespace A401089.RationalCauchy

open Lean.Grind Std
open OrderedRing Field.IsOrdered

abbrev Seq := Nat → Rat

def Bound (r x : Rat) : Prop := -r ≤ x ∧ x ≤ r

theorem bound_zero {r : Rat} (hr : 0 ≤ r) : Bound r 0 := by
  unfold Bound
  grind

theorem bound_mono {r s x : Rat} (hr : r ≤ s) (hx : Bound r x) : Bound s x := by
  unfold Bound at *
  grind

theorem bound_neg {r x : Rat} (h : Bound r x) : Bound r (-x) := by
  unfold Bound at *
  grind

theorem bound_add {r s x y : Rat} (hx : Bound r x) (hy : Bound s y) :
    Bound (r+s) (x+y) := by
  unfold Bound at *
  grind

theorem bound_mul_pos {r s x y : Rat} (hs : 0 ≤ s)
    (hx : Bound r x) (hy : Bound s y) : Bound (r*s) (x*y) := by
  unfold Bound at *
  have aux (X Y : Rat) (hX : X ≤ r) (hY : Y ≤ s) (h0 : 0 ≤ X) :
      X*Y ≤ r*s := by
    exact le_trans (mul_le_mul_of_nonneg_left hY h0)
      (mul_le_mul_of_nonneg_right hX hs)
  by_cases hx0 : 0 ≤ x
  · have hu := aux x y hx.2 hy.2 hx0
    have hl := aux x (-y) hx.2 (by grind) hx0
    grind
  · have hx1 : 0 ≤ -x := by grind
    have hu := aux (-x) (-y) (by grind) (by grind) hx1
    have hl := aux (-x) y (by grind) hy.2 hx1
    grind

def Bounded (a : Seq) : Prop := ∃ r : Rat, 0 < r ∧ ∀ n, Bound r (a n)

def Small (a : Seq) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N, ∀ n, N ≤ n → Bound ε (a n)

def Cauchy (a : Seq) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → Bound ε (a m-a n)

def Equivalent (a b : Seq) : Prop := Small (fun n => a n-b n)

theorem small_zero : Small (fun _ => 0) := by
  intro ε he
  exact ⟨0, fun _ _ => bound_zero (by grind)⟩

theorem small_neg {a : Seq} (ha : Small a) : Small (fun n => -a n) := by
  intro ε he
  obtain ⟨N,hN⟩ := ha ε he
  exact ⟨N, fun n hn => bound_neg (hN n hn)⟩

theorem small_add {a b : Seq} (ha : Small a) (hb : Small b) :
    Small (fun n => a n+b n) := by
  intro ε he
  have hh : 0 < ε/2 := by grind
  obtain ⟨A,hA⟩ := ha (ε/2) hh
  obtain ⟨B,hB⟩ := hb (ε/2) hh
  refine ⟨max A B, fun n hn => ?_⟩
  have h := bound_add (hA n (by omega)) (hB n (by omega))
  have hh' : ε/2+ε/2=ε := by grind
  rwa [hh'] at h

theorem equivalent_refl (a : Seq) : Equivalent a a := by
  intro ε he
  refine ⟨0, fun n _ => ?_⟩
  have h : a n-a n=0 := by grind
  dsimp only
  rw [h]
  exact bound_zero (by grind)

theorem equivalent_symm {a b : Seq} (h : Equivalent a b) : Equivalent b a := by
  intro ε he
  obtain ⟨N,hN⟩ := h ε he
  refine ⟨N, fun n hn => ?_⟩
  have h' : b n-a n= -(a n-b n) := by grind
  dsimp only
  rw [h']
  exact bound_neg (hN n hn)

theorem equivalent_trans {a b c : Seq} (h : Equivalent a b) (g : Equivalent b c) :
    Equivalent a c := by
  have sum := small_add h g
  intro ε he
  obtain ⟨N,hN⟩ := sum ε he
  refine ⟨N, fun n hn => ?_⟩
  have h' : a n-c n=(a n-b n)+(b n-c n) := by grind
  dsimp only
  rw [h']
  exact hN n hn

structure Rep where
  seq : Seq
  bounded : Bounded seq
  cauchy : Cauchy seq

instance repSetoid : Setoid Rep :=
  ⟨fun a b => Equivalent a.seq b.seq,
    ⟨fun a => equivalent_refl a.seq, equivalent_symm, equivalent_trans⟩⟩

def Completion := Quotient repSetoid


theorem shrink (ε K : Rat) (he : 0 < ε) (hK : 0 ≤ K) :
    ∃ δ : Rat, 0 < δ ∧ K*δ ≤ ε := by
  have h1 : 0 < K+1 := by grind
  let δ := ε * (K+1)⁻¹
  have hp := inv_pos_iff.mpr h1
  have hd : 0 < δ := mul_pos he hp
  have hc : (K+1)*(K+1)⁻¹=1 := Field.mul_inv_cancel (by grind)
  have hh : δ*(K+1)=ε := by
    dsimp [δ]
    grind
  exact ⟨δ,hd,by grind⟩

theorem small_mul_bounded {a b : Seq} (ha : Small a) (hb : Bounded b) :
    Small (fun n => a n*b n) := by
  intro ε he
  obtain ⟨K,hK,hb⟩ := hb
  obtain ⟨δ,hδ,hle⟩ := shrink ε K he (by grind)
  obtain ⟨N,hN⟩ := ha δ hδ
  refine ⟨N,fun n hn => bound_mono (r := δ*K) (by grind) ?_⟩
  exact bound_mul_pos (by grind) (hN n hn) (hb n)

theorem cauchy_const (r : Rat) : Cauchy (fun _ => r) := by
  intro ε he
  refine ⟨0, fun _ _ _ _ => ?_⟩
  have h : r-r=0 := by grind
  dsimp only
  rw [h]
  exact bound_zero (by grind)

theorem bounded_const (r : Rat) : Bounded (fun _ => r) := by
  by_cases h : 0 ≤ r
  · exact ⟨1+r, by grind, fun _ => by unfold Bound; grind⟩
  · exact ⟨1-r, by grind, fun _ => by unfold Bound; grind⟩

theorem cauchy_add {a b : Seq} (ha : Cauchy a) (hb : Cauchy b) :
    Cauchy (fun n => a n+b n) := by
  intro ε he
  have hh : 0 < ε/2 := by grind
  obtain ⟨A,hA⟩ := ha (ε/2) hh
  obtain ⟨B,hB⟩ := hb (ε/2) hh
  refine ⟨max A B, fun m n hm hn => ?_⟩
  have h := bound_add (hA m n (by omega) (by omega)) (hB m n (by omega) (by omega))
  have hr : ε/2+ε/2=ε := by grind
  have hx : a m+b m-(a n+b n)=(a m-a n)+(b m-b n) := by grind
  dsimp only
  rwa [hr,← hx] at h

theorem cauchy_neg {a : Seq} (ha : Cauchy a) : Cauchy (fun n => -a n) := by
  intro ε he
  obtain ⟨N,hN⟩ := ha ε he
  refine ⟨N, fun m n hm hn => ?_⟩
  have h : -a m - -a n = -(a m-a n) := by grind
  dsimp only
  rw [h]
  exact bound_neg (hN m n hm hn)

theorem cauchy_mul {a b : Seq} (ha : Cauchy a) (hb : Cauchy b)
    (ba : Bounded a) (bb : Bounded b) : Cauchy (fun n => a n*b n) := by
  intro ε he
  obtain ⟨A,hA,ba⟩ := ba
  obtain ⟨B,hB,bb⟩ := bb
  obtain ⟨δ,hδ,hd⟩ := shrink ε (A+B) he (by grind)
  obtain ⟨U,hU⟩ := ha δ hδ
  obtain ⟨V,hV⟩ := hb δ hδ
  refine ⟨max U V, fun m n hm hn => ?_⟩
  have h1 := bound_mul_pos (r := A) (s := δ) (by grind) (ba m)
    (hV m n (by omega) (by omega))
  have h2 := bound_mul_pos (r := δ) (s := B) (by grind)
    (hU m n (by omega) (by omega)) (bb n)
  have h3 := bound_add h1 h2
  have hd' : A*δ+δ*B ≤ ε := by grind
  have hexp : a m*b m-a n*b n=a m*(b m-b n)+(a m-a n)*b n := by grind
  dsimp only
  rw [hexp]
  exact bound_mono hd' h3

def repConst (r : Rat) : Rep := ⟨fun _ => r,bounded_const r,cauchy_const r⟩

def repAdd (a b : Rep) : Rep where
  seq n := a.seq n+b.seq n
  bounded := by
    obtain ⟨A,hA,ba⟩ := a.bounded
    obtain ⟨B,hB,bb⟩ := b.bounded
    exact ⟨A+B,by grind,fun n => bound_add (ba n) (bb n)⟩
  cauchy := cauchy_add a.cauchy b.cauchy

def repNeg (a : Rep) : Rep where
  seq n := -a.seq n
  bounded := by
    obtain ⟨A,hA,ba⟩ := a.bounded
    exact ⟨A,hA,fun n => bound_neg (ba n)⟩
  cauchy := cauchy_neg a.cauchy

def repMul (a b : Rep) : Rep where
  seq n := a.seq n*b.seq n
  bounded := by
    obtain ⟨A,hA,ba⟩ := a.bounded
    obtain ⟨B,hB,bb⟩ := b.bounded
    exact ⟨A*B,mul_pos hA hB,fun n => bound_mul_pos (by grind) (ba n) (bb n)⟩
  cauchy := cauchy_mul a.cauchy b.cauchy a.bounded b.bounded


theorem repAdd_eq {a a' b b' : Rep} (ha : a ≈ a') (hb : b ≈ b') :
    repAdd a b ≈ repAdd a' b' := by
  change Equivalent a.seq a'.seq at ha
  change Equivalent b.seq b'.seq at hb
  change Equivalent (repAdd a b).seq (repAdd a' b').seq
  have h (n : Nat) : (repAdd a b).seq n-(repAdd a' b').seq n =
      (a.seq n-a'.seq n)+(b.seq n-b'.seq n) := by simp only [repAdd]; grind
  exact (fun ε he => by simpa only [h] using small_add ha hb ε he)

theorem repNeg_eq {a b : Rep} (ha : a ≈ b) : repNeg a ≈ repNeg b := by
  change Equivalent a.seq b.seq at ha
  change Equivalent (repNeg a).seq (repNeg b).seq
  have h (n : Nat) : (repNeg a).seq n-(repNeg b).seq n = -(a.seq n-b.seq n) := by
    simp only [repNeg]
    grind
  exact (fun ε he => by simpa only [h] using small_neg ha ε he)

theorem repMul_eq {a a' b b' : Rep} (ha : a ≈ a') (hb : b ≈ b') :
    repMul a b ≈ repMul a' b' := by
  change Equivalent a.seq a'.seq at ha
  change Equivalent b.seq b'.seq at hb
  change Equivalent (repMul a b).seq (repMul a' b').seq
  have h (n : Nat) : (repMul a b).seq n-(repMul a' b').seq n =
      (b.seq n-b'.seq n)*a.seq n+(a.seq n-a'.seq n)*b'.seq n := by
    simp only [repMul]
    grind
  intro ε he
  simpa only [h] using (small_add (small_mul_bounded hb a.bounded)
    (small_mul_bounded ha b'.bounded) ε he)

def classOf (a : Rep) : Completion := Quotient.mk _ a

def const (r : Rat) : Completion := classOf (repConst r)

def add (a b : Completion) : Completion :=
  Quotient.liftOn₂ a b (fun x y => classOf (repAdd x y))
    (fun _ _ _ _ hx hy => Quotient.sound (repAdd_eq hx hy))

def neg (a : Completion) : Completion :=
  Quotient.liftOn a (fun x => classOf (repNeg x))
    (fun _ _ h => Quotient.sound (repNeg_eq h))

def mul (a b : Completion) : Completion :=
  Quotient.liftOn₂ a b (fun x y => classOf (repMul x y))
    (fun _ _ _ _ hx hy => Quotient.sound (repMul_eq hx hy))

theorem classOf_const (r : Rat) : classOf (repConst r) = const r := rfl

theorem classOf_eq_of_pointwise (a b : Rep) (h : ∀ n, a.seq n = b.seq n) :
    classOf a = classOf b := by
  apply Quotient.sound
  change Equivalent a.seq b.seq
  have eq : a.seq = b.seq := funext h
  rw [eq]
  exact equivalent_refl _

theorem add_assoc (a b c : Completion) : add (add a b) c = add a (add b c) := by
  refine Quotient.inductionOn₃ a b c (fun a b c => ?_)
  change classOf (repAdd (repAdd a b) c) = classOf (repAdd a (repAdd b c))
  apply classOf_eq_of_pointwise
  intro i
  simp only [repAdd]
  grind

theorem add_comm (a b : Completion) : add a b = add b a := by
  refine Quotient.inductionOn₂ a b (fun a b => ?_)
  change classOf (repAdd a b) = classOf (repAdd b a)
  apply classOf_eq_of_pointwise
  intro i
  simp only [repAdd]
  grind

theorem add_zero (a : Completion) : add a (const 0) = a := by
  refine Quotient.inductionOn a (fun a => ?_)
  change classOf (repAdd a (repConst 0)) = classOf a
  apply classOf_eq_of_pointwise
  intro i
  simp only [repAdd, repConst]
  grind

theorem neg_add (a : Completion) : add (neg a) a = const 0 := by
  refine Quotient.inductionOn a (fun a => ?_)
  change classOf (repAdd (repNeg a) a) = classOf (repConst 0)
  apply classOf_eq_of_pointwise
  intro i
  simp only [repAdd, repNeg, repConst]
  grind

theorem mul_assoc (a b c : Completion) : mul (mul a b) c = mul a (mul b c) := by
  refine Quotient.inductionOn₃ a b c (fun a b c => ?_)
  change classOf (repMul (repMul a b) c) = classOf (repMul a (repMul b c))
  apply classOf_eq_of_pointwise
  intro i
  simp only [repMul]
  grind

theorem mul_comm (a b : Completion) : mul a b = mul b a := by
  refine Quotient.inductionOn₂ a b (fun a b => ?_)
  change classOf (repMul a b) = classOf (repMul b a)
  apply classOf_eq_of_pointwise
  intro i
  simp only [repMul]
  grind

theorem mul_one (a : Completion) : mul a (const 1) = a := by
  refine Quotient.inductionOn a (fun a => ?_)
  change classOf (repMul a (repConst 1)) = classOf a
  apply classOf_eq_of_pointwise
  intro i
  simp only [repMul, repConst]
  grind

theorem mul_zero (a : Completion) : mul a (const 0) = const 0 := by
  refine Quotient.inductionOn a (fun a => ?_)
  change classOf (repMul a (repConst 0)) = classOf (repConst 0)
  apply classOf_eq_of_pointwise
  intro i
  simp only [repMul, repConst]
  grind

theorem mul_add (a b c : Completion) : mul a (add b c) = add (mul a b) (mul a c) := by
  refine Quotient.inductionOn₃ a b c (fun a b c => ?_)
  change classOf (repMul a (repAdd b c)) = classOf (repAdd (repMul a b) (repMul a c))
  apply classOf_eq_of_pointwise
  intro i
  simp only [repMul,repAdd]
  grind

theorem const_injective {r s : Rat} (h : const r = const s) : r = s := by
  by_cases h' : r = s
  · exact h'
  have H : Equivalent (repConst r).seq (repConst s).seq := Quotient.exact h
  by_cases hlt : r < s
  · obtain ⟨N,hN⟩ := H ((s-r)/2) (by grind)
    have hh := hN N (by omega)
    simp only [repConst, Bound] at hh
    grind
  · obtain ⟨N,hN⟩ := H ((r-s)/2) (by grind)
    have hh := hN N (by omega)
    simp only [repConst, Bound] at hh
    grind


def PositiveRep (a : Seq) : Prop := ∃ δ : Rat, 0 < δ ∧ ∃ N, ∀ n, N ≤ n → δ ≤ a n

theorem positive_transfer {a b : Seq} (hab : Equivalent a b) (ha : PositiveRep a) :
    PositiveRep b := by
  obtain ⟨δ,hδ,A,hA⟩ := ha
  have hh : 0 < δ/2 := by grind
  obtain ⟨B,hB⟩ := hab (δ/2) hh
  refine ⟨δ/2,hh,max A B,fun n hn => ?_⟩
  have h1 := hA n (by omega)
  have h2 := hB n (by omega)
  change - (δ/2) ≤ a n-b n ∧ a n-b n ≤ δ/2 at h2
  grind

def positive (a : Completion) : Prop :=
  Quotient.liftOn a (fun x => PositiveRep x.seq) (fun _ _ h => propext
    ⟨positive_transfer h, positive_transfer (equivalent_symm h)⟩)

theorem positive_add (a b : Completion) (ha : positive a) (hb : positive b) :
    positive (add a b) := by
  revert ha hb
  refine Quotient.inductionOn₂ a b (fun a b => ?_)
  intro ha hb
  change PositiveRep a.seq at ha
  change PositiveRep b.seq at hb
  change PositiveRep (repAdd a b).seq
  obtain ⟨d,hd,A,hA⟩ := ha
  obtain ⟨e,he,B,hB⟩ := hb
  refine ⟨d+e,by grind,max A B,fun n hn => ?_⟩
  simp only [repAdd]
  have h1 := hA n (by omega)
  have h2 := hB n (by omega)
  grind

theorem positive_mul (a b : Completion) (ha : positive a) (hb : positive b) :
    positive (mul a b) := by
  revert ha hb
  refine Quotient.inductionOn₂ a b (fun a b => ?_)
  intro ha hb
  change PositiveRep a.seq at ha
  change PositiveRep b.seq at hb
  change PositiveRep (repMul a b).seq
  obtain ⟨d,hd,A,hA⟩ := ha
  obtain ⟨e,he,B,hB⟩ := hb
  refine ⟨d*e,mul_pos hd he,max A B,fun n hn => ?_⟩
  change d*e ≤ a.seq n*b.seq n
  have h1 := hA n (by omega)
  have h2 := hB n (by omega)
  exact le_trans (mul_le_mul_of_nonneg_right h1 (by grind))
    (mul_le_mul_of_nonneg_left h2 (by grind))

theorem positive_const_iff (r : Rat) : positive (const r) ↔ 0 < r := by
  change PositiveRep (repConst r).seq ↔ _
  constructor
  · rintro ⟨d,hd,N,hN⟩
    have h : d ≤ r := hN N (by omega)
    grind
  · intro h
    exact ⟨r,h,0,fun _ _ => by change r ≤ r; grind⟩

theorem positive_not_neg (a : Completion) (ha : positive a) : ¬ positive (neg a) := by
  revert ha
  refine Quotient.inductionOn a (fun a => ?_)
  intro ha hb
  change PositiveRep a.seq at ha
  change PositiveRep (repNeg a).seq at hb
  obtain ⟨d,hd,A,hA⟩ := ha
  obtain ⟨e,he,B,hB⟩ := hb
  have h1 := hA (max A B) (by omega)
  have h2 : e ≤ -a.seq (max A B) := hB (max A B) (by omega)
  grind

theorem small_of_const_zero (a : Rep) :
    classOf a = const 0 ↔ Small a.seq := by
  have h (n : Nat) : a.seq n-(repConst 0).seq n=a.seq n := by
    simp only [repConst]
    grind
  constructor
  · intro h'
    have h'' : Equivalent a.seq (repConst 0).seq := Quotient.exact h'
    intro ε hε
    simpa only [h] using h'' ε hε
  · intro h'
    apply Quotient.sound
    change Equivalent a.seq (repConst 0).seq
    intro ε hε
    simpa only [h] using h' ε hε

theorem signed_tail (a : Rep) (h : ¬ Small a.seq) :
    PositiveRep a.seq ∨ PositiveRep (fun n => -a.seq n) := by
  classical
  unfold Small at h
  simp only [Classical.not_forall, _root_.not_exists] at h
  obtain ⟨ε,hε,ha⟩ := h
  have hr : 0 < ε/2 := by grind
  obtain ⟨N,hN⟩ := a.cauchy (ε/2) hr
  obtain ⟨m,hm,hb⟩ := ha N
  unfold Bound at hb
  by_cases hp : ε < a.seq m
  · left
    refine ⟨ε/2,hr,N,fun n hn => ?_⟩
    have hh := (hN n m hn hm).1
    grind
  · right
    have hlow : a.seq m < -ε := by grind
    refine ⟨ε/2,hr,N,fun n hn => ?_⟩
    have hh := (hN n m hn hm).2
    grind

theorem trichotomy_zero (a : Completion) :
    positive a ∨ a = const 0 ∨ positive (neg a) := by
  refine Quotient.inductionOn a (fun a => ?_)
  by_cases h : Small a.seq
  · exact Or.inr (Or.inl ((small_of_const_zero a).mpr h))
  · rcases signed_tail a h with ha | ha
    · exact Or.inl ha
    · exact Or.inr (Or.inr ha)


def repShift (a : Rep) (N : Nat) : Rep where
  seq n := a.seq (n+N)
  bounded := by
    obtain ⟨A,hA,h⟩ := a.bounded
    exact ⟨A,hA,fun n => h (n+N)⟩
  cauchy := by
    intro ε he
    obtain ⟨M,hM⟩ := a.cauchy ε he
    exact ⟨M,fun m n hm hn => hM (m+N) (n+N) (by omega) (by omega)⟩

theorem shift_eq (a : Rep) (N : Nat) : classOf (repShift a N) = classOf a := by
  apply Quotient.sound
  change Equivalent (repShift a N).seq a.seq
  intro ε he
  obtain ⟨M,hM⟩ := a.cauchy ε he
  exact ⟨M,fun n hn => hM (n+N) n (by omega) hn⟩

theorem inv_bound {x d : Rat} (hd : 0 < d) (h : d ≤ x) :
    Bound d⁻¹ x⁻¹ := by
  have hp : 0 < x := by grind
  have hd' := inv_pos_iff.mpr hd
  have hx' := inv_pos_iff.mpr hp
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ d⁻¹ by grind)
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ x⁻¹ by grind)
  have hc1 : d⁻¹*d=1 := Field.inv_mul_cancel (by grind)
  have hc2 : x*x⁻¹=1 := Field.mul_inv_cancel (by grind)
  unfold Bound
  grind

def repInv (a : Rep) (d : Rat) (hd : 0 < d) (h : ∀ n, d ≤ a.seq n) : Rep where
  seq n := (a.seq n)⁻¹
  bounded := ⟨d⁻¹,inv_pos_iff.mpr hd,fun n => inv_bound hd (h n)⟩
  cauchy := by
    intro ε he
    have hd' := inv_pos_iff.mpr hd
    obtain ⟨δ,hδ,hδ'⟩ := shrink ε (d⁻¹*d⁻¹) he (by exact mul_nonneg (by grind) (by grind))
    obtain ⟨N,hN⟩ := a.cauchy δ hδ
    refine ⟨N,fun m n hm hn => ?_⟩
    have b₁ := inv_bound hd (h m)
    have b₂ := inv_bound hd (h n)
    have hbd := bound_mul_pos (show 0 ≤ d⁻¹ by grind) b₁ b₂
    have htotal := bound_mul_pos (show 0 ≤ d⁻¹*d⁻¹ by
      exact mul_nonneg (by grind) (by grind)) (hN n m hn hm) hbd
    have hp : 0 < a.seq m := by have := h m; grind
    have hq : 0 < a.seq n := by have := h n; grind
    have hc1 : a.seq m*(a.seq m)⁻¹=1 := Field.mul_inv_cancel (by grind)
    have hc2 : a.seq n*(a.seq n)⁻¹=1 := Field.mul_inv_cancel (by grind)
    have heq : (a.seq m)⁻¹-(a.seq n)⁻¹ =
        (a.seq n-a.seq m)*((a.seq m)⁻¹*(a.seq n)⁻¹) := by grind
    dsimp only
    rw [heq]
    exact bound_mono (by grind) htotal

theorem inverse_positive_witness (a : Completion) (ha : positive a) :
    ∃ b : Completion, mul a b = const 1 := by
  revert ha
  refine Quotient.inductionOn a (fun a => ?_)
  change PositiveRep a.seq → ∃ b : Completion, mul (classOf a) b = const 1
  rintro ⟨d,hd,N,hN⟩
  let a' := repShift a N
  have hs : classOf a' = classOf a := shift_eq a N
  have ht (n) : d ≤ a'.seq n := hN (n+N) (by omega)
  let b := repInv a' d hd ht
  refine ⟨classOf b, ?_⟩
  rw [← hs]
  change classOf (repMul a' b) = classOf (repConst 1)
  apply classOf_eq_of_pointwise
  intro n
  change a'.seq n*(a'.seq n)⁻¹=1
  exact Field.mul_inv_cancel (by have := ht n; grind)

theorem neg_mul (a b : Completion) : mul (neg a) b = neg (mul a b) := by
  refine Quotient.inductionOn₂ a b (fun a b => ?_)
  change classOf (repMul (repNeg a) b) = classOf (repNeg (repMul a b))
  apply classOf_eq_of_pointwise
  intro n
  simp only [repMul,repNeg]
  grind

theorem neg_neg (a : Completion) : neg (neg a) = a := by
  refine Quotient.inductionOn a (fun a => ?_)
  change classOf (repNeg (repNeg a)) = classOf a
  apply classOf_eq_of_pointwise
  intro n
  simp only [repNeg]
  grind

theorem inverse_witness (a : Completion) (ha : a ≠ const 0) :
    ∃ b : Completion, mul a b = const 1 := by
  rcases trichotomy_zero a with hp | h0 | hn
  · exact inverse_positive_witness a hp
  · exact False.elim (ha h0)
  · obtain ⟨b,hb⟩ := inverse_positive_witness (neg a) hn
    refine ⟨neg b, ?_⟩
    calc
      mul a (neg b) = neg (mul a b) := by rw [mul_comm a, neg_mul, mul_comm b]
      _ = mul (neg a) b := (neg_mul a b).symm
      _ = const 1 := hb


theorem const_add (a b : Rat) : const (a+b) = add (const a) (const b) := by
  apply classOf_eq_of_pointwise
  intro n
  rfl

theorem const_neg (a : Rat) : const (-a) = neg (const a) := by
  apply classOf_eq_of_pointwise
  intro n
  rfl

def powNat (a : Completion) : Nat → Completion
  | 0 => const 1
  | n+1 => mul (powNat a n) a

instance : CommRing Completion where
  add := add
  neg := neg
  sub a b := add a (neg b)
  mul := mul
  natCast := ⟨fun n => const (n : Rat)⟩
  ofNat n := ⟨const (n : Rat)⟩
  intCast := ⟨fun n => const (n : Rat)⟩
  nsmul := ⟨fun n a => mul (const (n : Rat)) a⟩
  zsmul := ⟨fun n a => mul (const (n : Rat)) a⟩
  npow := ⟨powNat⟩
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_one := mul_one
  one_mul a := by change mul (const 1) a = a; rw [mul_comm, mul_one]
  left_distrib := mul_add
  right_distrib a b c := by
    change mul (add a b) c = add (mul a c) (mul b c)
    rw [mul_comm (add a b) c, mul_add, mul_comm c a, mul_comm c b]
  zero_mul a := by change mul (const 0) a = const 0; rw [mul_comm, mul_zero]
  mul_zero := mul_zero
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change const (↑(n+1) : Rat) = add (const (n : Rat)) (const 1)
    rw [← const_add]
    congr 1
    exact Semiring.ofNat_succ (α := Rat) n
  neg_add_cancel := neg_add
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i a := by
    change mul (const (↑(-i) : Rat)) a = neg (mul (const (i : Rat)) a)
    rw [Ring.intCast_neg, const_neg, neg_mul]
  zsmul_natCast_eq_nsmul n a := by
    change mul (const (↑(↑n : Int) : Rat)) a = mul (const (n : Rat)) a
    have h : (↑(↑n : Int) : Rat) = (n : Rat) := Ring.intCast_ofNat (α := Rat) n
    rw [h]
  intCast_ofNat n := by
    change const (↑(↑n : Int) : Rat) = const (n : Rat)
    exact congrArg const (Ring.intCast_ofNat (α := Rat) n)
  intCast_neg n := by
    change const (↑(-n) : Rat) = neg (const (n : Rat))
    rw [Ring.intCast_neg, const_neg]
  mul_comm := mul_comm

noncomputable def inverse (a : Completion) : Completion := by
  classical
  exact if h : a = const 0 then const 0 else Classical.choose (inverse_witness a h)

theorem inverse_zero : inverse (const 0) = const 0 := by simp [inverse]

theorem inverse_cancel {a : Completion} (ha : a ≠ const 0) :
    mul a (inverse a) = const 1 := by
  unfold inverse
  rw [dite_eq_right ha]
  exact Classical.choose_spec (inverse_witness a ha)

theorem inverse_one : inverse (const 1) = const 1 := by
  have h : const 1 ≠ const 0 := by intro h; have := const_injective h; grind
  have h' := inverse_cancel h
  rw [mul_comm, mul_one] at h'
  exact h'

theorem inverse_inverse (a : Completion) : inverse (inverse a) = a := by
  by_cases ha : a = const 0
  · simp [ha, inverse_zero]
  have hc := inverse_cancel ha
  have hi : inverse a ≠ const 0 := by
    intro he
    rw [he, mul_zero] at hc
    have := const_injective hc
    grind
  have hd := inverse_cancel hi
  calc
    inverse (inverse a) = mul (const 1) (inverse (inverse a)) := by rw [mul_comm, mul_one]
    _ = mul a (mul (inverse a) (inverse (inverse a))) := by rw [← mul_assoc, hc]
    _ = a := by rw [hd, mul_one]

noncomputable def powInt (a : Completion) : Int → Completion
  | .ofNat n => powNat a n
  | .negSucc n => inverse (powNat a (n+1))

noncomputable instance : Field Completion where
  inv := inverse
  div a b := mul a (inverse b)
  zpow := ⟨powInt⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := by intro h; have := const_injective h; grind
  inv_zero := inverse_zero
  mul_inv_cancel := inverse_cancel
  zpow_zero _ := rfl
  zpow_succ a n := by
    change powInt a (Int.ofNat n+1)=mul (powInt a (Int.ofNat n)) a
    have hn : Int.ofNat n+1=Int.ofNat (n+1) := rfl
    rw [hn]
    rfl
  zpow_neg a n := by
    change powInt a (-n) = inverse (powInt a n)
    cases n with
    | ofNat n =>
      cases n with
      | zero => exact (inverse_one).symm
      | succ n => rfl
    | negSucc n => exact (inverse_inverse _).symm


instance : LT Completion := ⟨fun a b => positive (b-a)⟩
instance : LE Completion := ⟨fun a b => a < b ∨ a = b⟩

theorem positive_iff_zero_lt (a : Completion) : positive a ↔ 0 < a := by
  change positive a ↔ positive (a-(0:Completion))
  have h : a-(0:Completion)=a := by grind
  rw [h]

theorem lt_exact {a b : Completion} : a < b ↔ positive (b-a) := Iff.rfl
theorem le_exact {a b : Completion} : a ≤ b ↔ a < b ∨ a = b := Iff.rfl

theorem complete_lt_trans {a b c : Completion} (h1 : a < b) (h2 : b < c) : a < c := by
  rw [lt_exact] at *
  have h : c-a = (b-a)+(c-b) := by grind
  rw [h]
  exact positive_add (b-a) (c-b) h1 h2

theorem complete_lt_asymm {a b : Completion} (h : a < b) : ¬b < a := by
  rw [lt_exact] at *
  have h' : a-b = -(b-a) := by grind
  rw [h']
  exact positive_not_neg (b-a) h

theorem complete_lt_ne {a b : Completion} (h : a < b) : a ≠ b := by
  intro hh
  subst b
  exact complete_lt_asymm h h

theorem complete_trichotomy (a b : Completion) : a < b ∨ a = b ∨ b < a := by
  rcases trichotomy_zero (b-a) with h | h | h
  · exact Or.inl h
  · have hz : (const 0 : Completion) = 0 := rfl
    rw [hz] at h
    exact Or.inr (Or.inl (by grind))
  · right
    right
    rw [lt_exact]
    have h' : a-b = -(b-a) := by grind
    rw [h']
    exact h

instance : IsPreorder Completion where
  le_refl a := Or.inr rfl
  le_trans a b c hab hbc := by
    rw [le_exact] at *
    rcases hab with hab|rfl
    · rcases hbc with hbc|rfl
      · exact Or.inl (complete_lt_trans hab hbc)
      · exact Or.inl hab
    · exact hbc

instance : IsPartialOrder Completion where
  le_antisymm a b ha hb := by
    rcases ha with h|h
    · exact False.elim (hb.elim (complete_lt_asymm h) (fun h' => complete_lt_ne h h'.symm))
    · exact h

instance : IsLinearOrder Completion where
  le_total a b := by
    rcases complete_trichotomy a b with h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)

instance : LawfulOrderLT Completion where
  lt_iff a b := by
    constructor
    · intro h
      exact ⟨Or.inl h, fun h' => h'.elim (complete_lt_asymm h)
        (fun hh => complete_lt_ne h hh.symm)⟩
    · rintro ⟨h,hn⟩
      exact h.elim id (fun hh => False.elim (hn (Or.inr hh.symm)))

instance : OrderedRing Completion where
  add_le_left_iff c := by
    rename_i a b
    rw [le_exact, le_exact, lt_exact, lt_exact]
    have h : b+c-(a+c)=b-a := by grind
    rw [h]
    have he : a+c=b+c ↔ a=b := by
      constructor
      · intro h'; grind
      · intro h'; rw [h']
    rw [he]
  zero_lt_one := by
    apply (positive_iff_zero_lt (const 1)).mp
    exact (positive_const_iff 1).mpr (by grind)
  mul_lt_mul_of_pos_left hab hc := by
    rename_i a b c
    rw [lt_exact] at hab ⊢
    have hc' := (positive_iff_zero_lt c).mpr hc
    have h : c*b-c*a=c*(b-a) := by grind
    rw [h]
    exact positive_mul c (b-a) hc' hab
  mul_lt_mul_of_pos_right hab hc := by
    rename_i a b c
    rw [lt_exact] at hab ⊢
    have hc' := (positive_iff_zero_lt c).mpr hc
    have h : b*c-a*c=(b-a)*c := by grind
    rw [h]
    exact positive_mul (b-a) c hab hc'


structure Bracket (f : Rat → Rat) where
  lo : Rat
  hi : Rat
  sorted : lo ≤ hi
  lo_sign : f lo ≤ 0
  hi_sign : 0 ≤ f hi

def midpoint {f : Rat → Rat} (b : Bracket f) := (b.lo+b.hi)/2

def bisect {f : Rat → Rat} (b : Bracket f) : Bracket f :=
  if h : f (midpoint b) ≤ 0 then
    ⟨midpoint b,b.hi,by have := b.sorted; unfold midpoint; grind,h,b.hi_sign⟩
  else
    ⟨b.lo,midpoint b,by have := b.sorted; unfold midpoint; grind,b.lo_sign,by grind⟩

theorem bisect_halves {f : Rat → Rat} (b : Bracket f) :
    2*((bisect b).hi-(bisect b).lo)=b.hi-b.lo := by
  unfold bisect
  split <;> dsimp [midpoint] <;> grind

theorem bisect_nested {f : Rat → Rat} (b : Bracket f) :
    b.lo ≤ (bisect b).lo ∧ (bisect b).hi ≤ b.hi := by
  have hh := b.sorted
  unfold bisect
  split <;> dsimp [midpoint] <;> grind

def bisectN {f : Rat → Rat} (b : Bracket f) : Nat → Bracket f
  | 0 => b
  | n+1 => bisect (bisectN b n)

theorem bisectN_nested {f : Rat → Rat} (b : Bracket f) {n m : Nat}
    (hm : n ≤ m) :
    (bisectN b n).lo ≤ (bisectN b m).lo ∧ (bisectN b m).hi ≤ (bisectN b n).hi := by
  induction m with
  | zero =>
    have h : n=0 := by omega
    subst n
    constructor <;> grind
  | succ m ih =>
    by_cases h : n ≤ m
    · have q := ih h
      have r := bisect_nested (bisectN b m)
      change _ ≤ (bisect (bisectN b m)).lo ∧ (bisect (bisectN b m)).hi ≤ _
      constructor <;> grind
    · have eq : n=m+1 := by omega
      subst n
      constructor <;> grind

theorem bisectN_width_bound {f : Rat → Rat} (b : Bracket f) (n : Nat) :
    0 ≤ (bisectN b n).hi-(bisectN b n).lo ∧
      ((bisectN b n).hi-(bisectN b n).lo)*((n:Rat)+1) ≤ b.hi-b.lo := by
  induction n with
  | zero =>
    change 0 ≤ b.hi-b.lo ∧ (b.hi-b.lo)*((0:Rat)+1) ≤ b.hi-b.lo
    have := b.sorted
    grind
  | succ n ih =>
    let W := (bisectN b (n+1)).hi-(bisectN b (n+1)).lo
    have p := (bisectN b (n+1)).sorted
    have hw : 0 ≤ W := by dsimp [W]; grind
    have hb := bisect_halves (bisectN b n)
    change 2*W = _ at hb
    have hc : ((n+1 : Nat):Rat) = (n:Rat)+1 := Semiring.ofNat_succ (α := Rat) n
    refine ⟨hw,?_⟩
    change W*(((n+1 : Nat):Rat)+1) ≤ _
    rw [hc]
    have hnn : 0 ≤ (n:Rat) := OrderedRing.natCast_nonneg (a := n)
    calc
      W*((n:Rat)+1+1) ≤ W*(2*((n:Rat)+1)) :=
        mul_le_mul_of_nonneg_left (by grind) hw
      _ = (2*W)*((n:Rat)+1) := by grind
      _ ≤ b.hi-b.lo := by rw [hb]; exact ih.2

theorem rational_nat_bound (q : Rat) : ∃ n : Nat, q ≤ (n:Rat) := by
  refine ⟨q.ceil.toNat,?_⟩
  have h : q.ceil ≤ (q.ceil.toNat : Int) := by omega
  have h' : (q.ceil : Rat) ≤ ((q.ceil.toNat : Int):Rat) := Rat.intCast_le_intCast.mpr h
  have hcast : ((q.ceil.toNat : Int):Rat) = (q.ceil.toNat : Rat) :=
    Ring.intCast_ofNat (α := Rat) _
  rw [hcast] at h'
  exact le_trans Rat.le_ceil h'

theorem bisectN_width_small {f : Rat → Rat} (b : Bracket f) :
    Small (fun n => (bisectN b n).hi-(bisectN b n).lo) := by
  intro ε he
  obtain ⟨N,hN⟩ := rational_nat_bound ((b.hi-b.lo)/ε)
  refine ⟨N,fun n hn => ?_⟩
  have hc : (N:Rat) ≤ (n:Rat) := Rat.natCast_le_natCast.mpr hn
  have hε : 0 ≤ ε := by grind
  have hA := mul_le_mul_of_nonneg_right (le_trans hN hc) hε
  have hi : ε*ε⁻¹=1 := Field.mul_inv_cancel (by grind)
  rw [Field.div_eq_mul_inv] at hA
  let W := (bisectN b n).hi-(bisectN b n).lo
  have hB : W*((n:Rat)+1) ≤ b.hi-b.lo := (bisectN_width_bound b n).2
  have hnon : 0 ≤ W := (bisectN_width_bound b n).1
  change Bound ε W
  constructor
  · grind
  · have hA' : b.hi-b.lo ≤ (n:Rat)*ε := by
      have eq : (b.hi-b.lo)*ε⁻¹*ε = b.hi-b.lo := by grind
      rwa [eq] at hA
    have hC : (n:Rat)*ε ≤ ((n:Rat)+1)*ε := mul_le_mul_of_nonneg_right (by grind) hε
    have hD := le_trans hB (le_trans hA' hC)
    have hD' : W*((n:Rat)+1) ≤ ε*((n:Rat)+1) := by
      rw [CommSemiring.mul_comm ε]; exact hD
    by_cases h : W ≤ ε
    · exact h
    · have hp : 0 < (n:Rat)+1 := by
        have := OrderedRing.natCast_nonneg (R := Rat) (a := n)
        grind
      have hx : ε < W := by grind
      have hh := mul_lt_mul_of_pos_right hx hp
      grind



def leftSeq {f : Rat → Rat} (b : Bracket f) : Seq := fun n => (bisectN b n).lo

theorem leftSeq_range {f : Rat → Rat} (b : Bracket f) (n : Nat) :
    b.lo ≤ leftSeq b n ∧ leftSeq b n ≤ b.hi := by
  have hn := bisectN_nested b (Nat.zero_le n)
  have hh := (bisectN b n).sorted
  change b.lo ≤ (bisectN b n).lo ∧ (bisectN b n).lo ≤ b.hi
  change b.lo ≤ _ ∧ _ ≤ b.hi at hn
  grind

theorem leftSeq_cauchy {f : Rat → Rat} (b : Bracket f) : Cauchy (leftSeq b) := by
  intro ε he
  obtain ⟨N,hN⟩ := bisectN_width_small b ε he
  refine ⟨N,fun n m hn hm => ?_⟩
  unfold leftSeq Bound
  by_cases h : n ≤ m
  · have h1 := bisectN_nested b h
    have h2 := (bisectN b m).sorted
    have h3 := (hN n hn).2
    grind
  · have h1 := bisectN_nested b (show m ≤ n by omega)
    have h2 := (bisectN b n).sorted
    have h3 := (hN m hm).2
    grind

def leftRep {f : Rat → Rat} (b : Bracket f) : Rep where
  seq := leftSeq b
  bounded := by
    obtain ⟨A,hA⟩ := bounded_const b.lo
    obtain ⟨B,hB⟩ := bounded_const b.hi
    rcases hA with ⟨hAp,hAt⟩
    rcases hB with ⟨hBp,hBt⟩
    refine ⟨A+B,by grind,fun n => ?_⟩
    have hc := leftSeq_range b n
    have ha := hAt n
    have hb := hBt n
    unfold Bound at *
    grind
  cauchy := leftSeq_cauchy b

theorem bisection_values_small {f : Rat → Rat} (b : Bracket f) (L : Rat)
    (hL : 0 ≤ L)
    (hlip : ∀ x y, b.lo ≤ x → x ≤ y → y ≤ b.hi → f y-f x ≤ L*(y-x)) :
    Small (fun n => f (leftSeq b n)) := by
  intro ε he
  obtain ⟨δ,hδ,hδ'⟩ := shrink ε L he hL
  obtain ⟨N,hN⟩ := bisectN_width_small b δ hδ
  refine ⟨N, fun n hn => ?_⟩
  let z := bisectN b n
  have hB := bisectN_nested b (Nat.zero_le n)
  change b.lo ≤ z.lo ∧ z.hi ≤ b.hi at hB
  have hW : z.hi-z.lo ≤ δ := (hN n hn).2
  have h1 := hlip z.lo z.hi hB.1 z.sorted hB.2
  have h2 := mul_le_mul_of_nonneg_left hW hL
  have h3 := le_trans h1 (le_trans h2 hδ')
  have hlo := z.lo_sign
  have hhi := z.hi_sign
  change Bound ε (f z.lo)
  unfold Bound
  grind


theorem const_lt_class_iff (r : Rat) (a : Rep) :
    const r < classOf a ↔ PositiveRep (fun n => a.seq n-r) := by
  change positive (add (classOf a) (neg (const r))) ↔ _
  change PositiveRep (fun n => a.seq n+ -r) ↔ _
  have h (n : Nat) : a.seq n+ -r=a.seq n-r := by grind
  simp only [h]

theorem class_lt_const_iff (r : Rat) (a : Rep) :
    classOf a < const r ↔ PositiveRep (fun n => r-a.seq n) := by
  change positive (add (const r) (neg (classOf a))) ↔ _
  change PositiveRep (fun n => r+ -a.seq n) ↔ _
  have h (n : Nat) : r+ -a.seq n=r-a.seq n := by grind
  simp only [h]

theorem class_le_const_of_pointwise (r : Rat) (a : Rep) (h : ∀ n, a.seq n ≤ r) :
    classOf a ≤ const r := by
  rcases complete_trichotomy (classOf a) (const r) with h1|h1|h1
  · exact Or.inl h1
  · exact Or.inr h1
  · obtain ⟨d,hd,N,hN⟩ := (const_lt_class_iff r a).mp h1
    have h2 := hN N (by omega)
    have h3 := h N
    exact False.elim (by grind)

theorem const_le_class_of_pointwise (r : Rat) (a : Rep) (h : ∀ n, r ≤ a.seq n) :
    const r ≤ classOf a := by
  rcases complete_trichotomy (const r) (classOf a) with h1|h1|h1
  · exact Or.inl h1
  · exact Or.inr h1
  · obtain ⟨d,hd,N,hN⟩ := (class_lt_const_iff r a).mp h1
    have h2 := hN N (by omega)
    have h3 := h N
    exact False.elim (by grind)

/-- A signed rational bisection yields a zero in the completion whenever
its extended evaluation is pointwise on the quotient. -/
theorem bisection_root {f : Rat → Rat} (F : Completion → Completion)
    (b : Bracket f) (L : Rat) (hL : 0 ≤ L)
    (hlip : ∀ x y, b.lo ≤ x → x ≤ y → y ≤ b.hi → f y-f x ≤ L*(y-x))
    (hpoint : ∀ a : Rep, ∃ w : Rep,
      (∀ n, w.seq n = f (a.seq n)) ∧ F (classOf a) = classOf w) :
    ∃ a : Completion, const b.lo ≤ a ∧ a ≤ const b.hi ∧ F a = 0 := by
  obtain ⟨w,hw,he⟩ := hpoint (leftRep b)
  refine ⟨classOf (leftRep b),
    const_le_class_of_pointwise _ _ (fun n => (leftSeq_range b n).1),
    class_le_const_of_pointwise _ _ (fun n => (leftSeq_range b n).2),?_⟩
  rw [he]
  apply (small_of_const_zero w).mpr
  intro ε hε
  simpa only [hw, leftRep] using bisection_values_small b L hL hlip ε hε


def Horner {R : Type} [Add R] [Mul R] [OfNat R 0] (x : R) : List R → R
  | [] => 0
  | c :: cs => c+x*Horner x cs

def ratRad (x : Rat) := if 0 ≤ x then x else -x

theorem ratRad_nonnegative (x : Rat) : 0 ≤ ratRad x := by
  unfold ratRad
  split <;> grind

theorem ratRad_bounds (x : Rat) : Bound (ratRad x) x := by
  unfold ratRad Bound
  split <;> grind

def hornerRad (B : Rat) : List Rat → Rat
  | [] => 0
  | c::cs => ratRad c+B*hornerRad B cs

theorem hornerRad_nonnegative (B : Rat) (hB : 0 ≤ B) (p : List Rat) :
    0 ≤ hornerRad B p := by
  induction p with
  | nil => simp [hornerRad]
  | cons c cs ih =>
    simp only [hornerRad]
    have h1 := ratRad_nonnegative c
    have h2 := mul_nonneg hB ih
    grind

theorem hornerRad_bounds (B x : Rat) (hB : 0 ≤ B) (hx : Bound B x) (p : List Rat) :
    Bound (hornerRad B p) (Horner x p) := by
  induction p with
  | nil => change Bound 0 0; exact bound_zero (by grind)
  | cons c cs ih =>
    exact bound_add (ratRad_bounds c) (bound_mul_pos (hornerRad_nonnegative B hB cs) hx ih)

def hornerLip (B : Rat) : List Rat → Rat
  | [] => 0
  | _::cs => B*hornerLip B cs+hornerRad B cs

theorem hornerLip_nonnegative (B : Rat) (hB : 0 ≤ B) (p : List Rat) :
    0 ≤ hornerLip B p := by
  induction p with
  | nil => simp [hornerLip]
  | cons c cs ih =>
    simp only [hornerLip]
    have h1 := hornerRad_nonnegative B hB cs
    have h2 := mul_nonneg hB ih
    grind

theorem horner_lipschitz (B x y ρ : Rat) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hx : Bound B x) (hy : Bound B y) (hxy : Bound ρ (y-x)) (p : List Rat) :
    Bound (hornerLip B p*ρ) (Horner y p-Horner x p) := by
  induction p with
  | nil =>
    have h : Horner y ([] : List Rat)-Horner x []=0 := by simp only [Horner]; grind
    rw [h]
    exact bound_zero (mul_nonneg (hornerLip_nonnegative B hB []) hρ)
  | cons c cs ih =>
    have hp := mul_nonneg (hornerLip_nonnegative B hB cs) hρ
    have h1 := bound_mul_pos hp hy ih
    have h2 := bound_mul_pos (hornerRad_nonnegative B hB cs) hxy (hornerRad_bounds B x hB hx cs)
    have hr : hornerLip B (c::cs)*ρ = B*(hornerLip B cs*ρ)+ρ*hornerRad B cs := by
      simp only [hornerLip]
      grind
    have hd : Horner y (c::cs)-Horner x (c::cs) =
        y*(Horner y cs-Horner x cs)+(y-x)*Horner x cs := by
      simp only [Horner]
      grind
    rw [hr,hd]
    exact bound_add h1 h2

def hornerRep (a : Rep) : List Rat → Rep
  | [] => repConst 0
  | c::cs => repAdd (repConst c) (repMul a (hornerRep a cs))

theorem hornerRep_pointwise (a : Rep) (p : List Rat) (n : Nat) :
    (hornerRep a p).seq n = Horner (a.seq n) p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    change c+a.seq n*(hornerRep a cs).seq n = c+a.seq n*Horner (a.seq n) cs
    rw [ih]

theorem hornerRep_class (a : Rep) (p : List Rat) :
    Horner (classOf a) (p.map const) = classOf (hornerRep a p) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    change add (const c) (mul (classOf a) (Horner (classOf a) (cs.map const))) = _
    rw [ih]
    rfl

theorem rational_bracket_horner_root (p : List Rat) (b : Bracket (fun x => Horner x p)) :
    ∃ x : Completion, const b.lo ≤ x ∧ x ≤ const b.hi ∧ Horner x (p.map const) = 0 := by
  let B := ratRad b.lo+ratRad b.hi
  have hB : 0 ≤ B := by
    dsimp [B]
    have h1 := ratRad_nonnegative b.lo
    have h2 := ratRad_nonnegative b.hi
    grind
  have interval (x : Rat) (h1 : b.lo ≤ x) (h2 : x ≤ b.hi) : Bound B x := by
    have l := (ratRad_bounds b.lo).1
    have h := (ratRad_bounds b.hi).2
    have a := ratRad_nonnegative b.lo
    have b' := ratRad_nonnegative b.hi
    unfold Bound B
    grind
  refine bisection_root (fun x => Horner x (p.map const)) b (hornerLip B p)
    (hornerLip_nonnegative B hB p) ?_ ?_
  · intro x y hl hm hh
    have hxy : Bound (y-x) (y-x) := by unfold Bound; grind
    exact (horner_lipschitz B x y (y-x) hB (by grind)
      (interval x hl (by grind)) (interval y (by grind) hh) hxy p).2
  · intro a
    exact ⟨hornerRep a p,hornerRep_pointwise a p,hornerRep_class a p⟩


theorem pull_bracket (p : List Rat) (a b : Rep)
    (hab : classOf a < classOf b)
    (ha : Horner (classOf a) (p.map const) < 0)
    (hb : 0 < Horner (classOf b) (p.map const)) :
    ∃ c : Bracket (fun x => Horner x p),
       classOf a < const c.lo ∧ const c.hi < classOf b := by
  have hab' : PositiveRep (fun n => b.seq n + -a.seq n) := hab
  obtain ⟨G,hG,A,hA⟩ := hab'
  rw [hornerRep_class] at ha hb
  obtain ⟨da,hda,V,hV⟩ := (class_lt_const_iff 0 (hornerRep a p)).mp ha
  obtain ⟨db,hdb,W,hW⟩ := (const_lt_class_iff 0 (hornerRep b p)).mp hb
  obtain ⟨U,hU,hu⟩ := a.bounded
  obtain ⟨T,hT,ht⟩ := b.bounded
  let B := U+T+1
  have hB : 0 ≤ B := by dsimp [B]; grind
  let K := hornerLip B p
  have hK : 0 ≤ K := hornerLip_nonnegative B hB p
  let d := min da db
  have hd : 0 < d := by dsimp [d]; grind
  obtain ⟨r,hr,hr'⟩ := shrink (d/2) K (by grind) hK
  let δ := min r (min 1 (G/4))
  have hδ : 0 < δ := by dsimp [δ]; grind
  have hδ1 : δ ≤ 1 := by dsimp [δ]; grind
  have hδG : δ ≤ G/4 := by dsimp [δ]; grind
  have hδr : δ ≤ r := by dsimp [δ]; grind
  have hδK : K*δ ≤ d/2 := le_trans (mul_le_mul_of_nonneg_left hδr hK) hr'
  obtain ⟨I,hI⟩ := a.cauchy (δ/2) (by grind)
  obtain ⟨J,hJ⟩ := b.cauchy (δ/2) (by grind)
  let n := max (max A V) (max W (max I J))
  let x := a.seq n+δ
  let y := b.seq n-δ
  have hhA := hA n (by dsimp [n]; omega)
  have hhV := hV n (by dsimp [n]; omega)
  have hhW := hW n (by dsimp [n]; omega)
  dsimp only at hhV hhW
  rw [hornerRep_pointwise] at hhV hhW
  have hx : Bound B x := by
    have t := hu n
    unfold Bound B x at *
    grind
  have hy : Bound B y := by
    have t := ht n
    unfold Bound B y at *
    grind
  have hax : Bound B (a.seq n) := bound_mono (by dsimp [B]; grind) (hu n)
  have hby : Bound B (b.seq n) := bound_mono (by dsimp [B]; grind) (ht n)
  have hd1 : Bound δ (x-a.seq n) := by unfold Bound x; grind
  have hd2 : Bound δ (b.seq n-y) := by unfold Bound y; grind
  have h1 := (horner_lipschitz B (a.seq n) x δ hB (by grind) hax hx hd1 p).2
  have h2 := (horner_lipschitz B y (b.seq n) δ hB (by grind) hy hby hd2 p).2
  change Horner x p-Horner (a.seq n) p ≤ K*δ at h1
  change Horner (b.seq n) p-Horner y p ≤ K*δ at h2
  have hxy : x ≤ y := by dsimp [x,y]; grind
  have hfx : Horner x p ≤ 0 := by dsimp [d] at hδK; grind
  have hfy : 0 ≤ Horner y p := by dsimp [d] at hδK; grind
  refine ⟨⟨x,y,hxy,hfx,hfy⟩,?_ ,?_⟩
  · apply (class_lt_const_iff x a).mpr
    refine ⟨δ/2, by grind, n, fun m hm => ?_⟩
    have h := (hI m n (by dsimp [n] at hm ⊢; omega)
      (by dsimp [n]; omega)).2
    dsimp [x]
    grind
  · apply (const_lt_class_iff y b).mpr
    refine ⟨δ/2, by grind, n, fun m hm => ?_⟩
    have h := (hJ m n (by dsimp [n] at hm ⊢; omega)
      (by dsimp [n]; omega)).1
    dsimp [y]
    grind

theorem polynomial_ivp (p : List Rat) (a b : Completion)
    (hab : a < b) (ha : Horner a (p.map const) < 0)
    (hb : 0 < Horner b (p.map const)) :
    ∃ x : Completion, a < x ∧ x < b ∧ Horner x (p.map const) = 0 := by
  revert hab ha hb
  refine Quotient.inductionOn₂ a b (fun a b hab ha hb => ?_)
  obtain ⟨br,hl,hu⟩ := pull_bracket p a b hab ha hb
  obtain ⟨x,hx,hy,hz⟩ := rational_bracket_horner_root p br
  exact ⟨x,Preorder.lt_of_lt_of_le hl hx,Preorder.lt_of_le_of_lt hy hu,hz⟩


theorem horner_negated {R : Type} [CommRing R] (a : R) (p : List R) :
    Horner a (p.map (fun c => -c)) = -Horner a p := by
  induction p with
  | nil => simp only [List.map_nil, Horner]; grind
  | cons c cs ih =>
    simp only [List.map_cons, Horner, ih]
    grind

theorem polynomial_ivp_descending (p : List Rat) (a b : Completion)
    (hab : a < b) (ha : 0 < Horner a (p.map const))
    (hb : Horner b (p.map const) < 0) :
    ∃ x : Completion, a < x ∧ x < b ∧ Horner x (p.map const) = 0 := by
  let q := p.map (fun r => -r)
  have hq : q.map const = (p.map const).map (fun c : Completion => -c) := by
    simp only [q,List.map_map]
    apply List.map_congr_left
    intro r _
    exact const_neg r
  have hqa : Horner a (q.map const) < 0 := by rw [hq, horner_negated]; grind
  have hqb : 0 < Horner b (q.map const) := by rw [hq, horner_negated]; grind
  obtain ⟨x,hax,hxb,hz⟩ := polynomial_ivp q a b hab hqa hqb
  rw [hq,horner_negated] at hz
  exact ⟨x,hax,hxb,by grind⟩


def synthetic {R : Type} [CommRing R] (a : R) : List R → List R
  | [] => []
  | [_] => []
  | _::c::cs => Horner a (c::cs) :: synthetic a (c::cs)

theorem synthetic_length {R : Type} [CommRing R] (a : R) (p : List R) :
    (synthetic a p).length = p.length-1 := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons d ds =>
      simp only [synthetic,List.length_cons] at *
      omega

theorem synthetic_factor {R : Type} [CommRing R] (x a : R) (p : List R) :
    Horner x p-Horner a p=(x-a)*Horner x (synthetic a p) := by
  induction p with
  | nil => simp only [Horner,synthetic]; grind
  | cons c cs ih =>
    cases cs with
    | nil => simp only [Horner,synthetic]; grind
    | cons d ds =>
      simp only [synthetic]
      change c+x*Horner x (d::ds)-(c+a*Horner a (d::ds)) =
        (x-a)*(Horner a (d::ds)+x*Horner x (synthetic a (d::ds)))
      have hh : Horner x (d::ds)=Horner a (d::ds)+(x-a)*Horner x (synthetic a (d::ds)) := by
        grind
      rw [hh]
      grind

/-- A nonzero polynomial with a positive root has a least positive root.
Nonzero is expressed extensionally so trailing zero coefficients need
not be removed before synthetic division. -/
theorem least_positive_root (p : List Completion)
    (hnz : ∃ w : Completion, Horner w p ≠ 0)
    (hex : ∃ r : Completion, 0 < r ∧ Horner r p = 0) :
    ∃ r : Completion, 0 < r ∧ Horner r p = 0 ∧
      ∀ x : Completion, 0 < x → Horner x p = 0 → r ≤ x := by
  classical
  obtain ⟨r,hr,hpr⟩ := hex
  obtain ⟨w,hw⟩ := hnz
  let q := synthetic r p
  have factor (x : Completion) : Horner x p = (x-r)*Horner x q := by
    have hh := synthetic_factor x r p
    rw [hpr] at hh
    have heq : Horner x p-0=Horner x p := by grind
    rwa [heq] at hh
  have nzq : Horner w q ≠ 0 := by
    intro h
    exact hw (by rw [factor,h]; grind)
  have pl : 0 < p.length := by
    cases p with
    | nil => exact False.elim (hw rfl)
    | cons _ _ => simp
  have smaller : q.length < p.length := by
    dsimp [q]
    rw [synthetic_length]
    omega
  by_cases hq : ∃ u : Completion, 0 < u ∧ Horner u q = 0
  · obtain ⟨s,hs,hqs,hsmin⟩ := least_positive_root q ⟨w,nzq⟩ hq
    have hps : Horner s p = 0 := by rw [factor,hqs]; grind
    by_cases hsr : s ≤ r
    · refine ⟨s,hs,hps,fun x hx hp => ?_⟩
      by_cases he : x=r
      · simpa [he] using hsr
      · rw [factor] at hp
        have hqx : Horner x q = 0 := by grind
        exact hsmin x hx hqx
    · refine ⟨r,hr,hpr,fun x hx hp => ?_⟩
      by_cases he : x=r
      · rw [he]
        exact le_refl _
      · rw [factor] at hp
        have hqx : Horner x q = 0 := by grind
        have := hsmin x hx hqx
        grind
  · refine ⟨r,hr,hpr, fun x hx hp => ?_⟩
    by_cases he : x=r
    · rw [he]
      exact le_refl _
    · rw [factor] at hp
      have hqx : Horner x q = 0 := by grind
      exact False.elim (hq ⟨x,hx,hqx⟩)
termination_by p.length


theorem positive_before_first_zero (p : List Rat) (r : Completion)
    (hfirst : ∀ z : Completion, 0 < z → Horner z (p.map const) = 0 → r ≤ z)
    (hnear : ∀ z : Completion, 0 < z →
      ∃ t : Completion, 0 < t ∧ t < z ∧ 0 < Horner t (p.map const))
    (x : Completion) (hx : 0 < x) (hxr : x < r) :
    0 < Horner x (p.map const) := by
  rcases complete_trichotomy 0 (Horner x (p.map const)) with h | h | h
  · exact h
  · have hh := hfirst x hx h.symm
    grind
  · obtain ⟨t,ht,htx,htp⟩ := hnear x hx
    obtain ⟨q,htq,hqx,hp⟩ := polynomial_ivp_descending p t x htx htp h
    have hq0 := complete_lt_trans ht htq
    have hqr := complete_lt_trans hqx hxr
    have hh := hfirst q hq0 hp
    grind

end A401089.RationalCauchy
