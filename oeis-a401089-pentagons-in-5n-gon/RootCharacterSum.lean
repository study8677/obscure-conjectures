import PolynomialFrobenius

namespace A401089.RootCharacterSum
open Lean.Grind PrimitivePolynomial PolynomialFrobenius
attribute [local instance] Semiring.natCast Ring.intCast

variable {A : Type} [CommRing A]

def IsExactRoot (x : A) (n : Nat) : Prop :=
  x^n=1 ∧ ∀ d, 0<d → d<n → x^d≠1

theorem sumR_perm {xs ys : List Nat} (h : xs.Perm ys) (f : Nat → A) :
    sumR xs f=sumR ys f := by
  induction h with
  | nil => rfl
  | cons i h ih =>
    change f i+sumR _ f=f i+sumR _ f
    rw [ih]
  | swap i j tl =>
    change f j+(f i+sumR tl f)=f i+(f j+sumR tl f)
    grind
  | trans h h' ih ih' => exact ih.trans ih'

theorem sumR_filter_split (li : List Nat) (f : Nat → A) (p : Nat → Bool) :
    sumR li f=sumR (li.filter p) f+sumR (li.filter (fun i => !(p i))) f := by
  induction li with
  | nil => change (0:A)=0+0; grind
  | cons i li ih =>
    cases hp : p i with
    | false =>
      simp only [List.filter_cons,hp,Bool.not_false,Bool.false_eq_true,ite_true,ite_false]
      change f i+sumR li f=sumR (li.filter p) f+
        (f i+sumR (li.filter (fun i => !(p i))) f)
      rw [ih]
      grind
    | true =>
      simp only [List.filter_cons,hp,Bool.not_true,Bool.false_eq_true,ite_true,ite_false]
      change f i+sumR li f=(f i+sumR (li.filter p) f)+
        sumR (li.filter (fun i => !(p i))) f
      rw [ih]
      grind

theorem sumR_range_one (n : Nat) : sumR (List.range n) (fun _ => (1:A))=(n:A) := by
  induction n with
  | zero => change (0:A)=((0:Nat):A); exact Semiring.natCast_zero.symm
  | succ n ih =>
    rw [List.range_succ,sumR_append,ih,Semiring.natCast_succ]
    change (n:A)+(1+0)=(n:A)+1
    grind

theorem geometric_factor (x : A) (n : Nat) :
    (x-1)*sumR (List.range n) (fun j => x^j)=x^n-1 := by
  induction n with
  | zero => rw [Semiring.pow_zero]; change (x-1)*0=1-1; grind
  | succ n ih =>
    rw [List.range_succ,sumR_append,Semiring.pow_succ]
    have hh : sumR [n] (fun j => x^j)=x^n := by change x^n+0=x^n; grind
    rw [hh]
    calc
      _ = (x-1)*sumR (List.range n) (fun j => x^j)+(x-1)*x^n := by grind
      _ = _ := by rw [ih]; grind

theorem geometric_root_zero (x : A) (n : Nat) (hx : x^n=1) (hne : x≠1)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    sumR (List.range n) (fun j => x^j) = 0 := by
  have h1 := geometric_factor x n
  rw [hx] at h1
  have he : (1:A)-1=0 := by grind
  rw [he] at h1
  exact (dom _ _ h1).resolve_left (by intro h'; exact hne (by grind))

theorem root_exponent (x : A) (n d : Nat) (hx : x^n=1) :
    x^d=x^(d%n) := by
  conv => lhs; rw [← Nat.mod_add_div d n]
  rw [Semiring.pow_add,← pow_power,hx,Semiring.one_pow,Semiring.mul_one]

theorem root_eq_one_iff (x : A) (n d : Nat) (hn : 0<n) (hx : IsExactRoot x n) :
    x^d=1 ↔ n∣d := by
  rw [root_exponent x n d hx.1]
  constructor
  · intro h
    have hzero : d%n=0 := by
      by_cases hpos : 0<d%n
      · exact False.elim (hx.2 _ hpos (Nat.mod_lt _ hn) h)
      · omega
    exact Nat.dvd_of_mod_eq_zero hzero
  · intro h
    rw [Nat.mod_eq_zero_of_dvd h,Semiring.pow_zero]

theorem all_root_character (x : A) (n d : Nat) (hn : 0<n) (hx : IsExactRoot x n)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    sumR (List.range n) (fun j => x^(d*j)) = if n∣d then (n:A) else 0 := by
  have hx' : (x^d)^n=1 := by rw [pow_swap,hx.1,Semiring.one_pow]
  have he : (fun j : Nat => (x^d)^j)=(fun j => x^(d*j)) :=
    funext (pow_power x d)
  rw [← he]
  by_cases hdiv : n∣d
  · rw [ite_eq_left hdiv,(root_eq_one_iff x n d hn hx).mpr hdiv]
    have h : (fun j : Nat => (1:A)^j)=(fun _ => (1:A)) := funext Semiring.one_pow
    rw [h,sumR_range_one]
  · rw [ite_eq_right hdiv]
    exact geometric_root_zero (x^d) n hx'
      (fun h => hdiv ((root_eq_one_iff x n d hn hx).mp h)) dom

theorem root_power_block (x : A) (p l : Nat) (hp : 0<p)
    (hx : IsExactRoot x (p*l)) : IsExactRoot (x^p) l := by
  constructor
  · rw [pow_power]; exact hx.1
  · intro j h0 hlt
    rw [pow_power]
    exact hx.2 (p*j) (Nat.mul_pos hp h0) (Nat.mul_lt_mul_of_pos_left hlt hp)

theorem multiples_list (p l : Nat) (hp : 0<p) :
    ((List.range (p*l)).filter (fun j => decide (p∣j))).Perm
      ((List.range l).map (fun j => p*j)) := by
  have nodup1 : List.Nodup ((List.range (p*l)).filter (fun j => decide (p∣j))) :=
    List.Pairwise.filter _ List.nodup_range
  have nodup2 : List.Nodup ((List.range l).map (fun j => p*j)) := by
    unfold List.Nodup
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    intro i j hne he
    exact hne (Nat.eq_of_mul_eq_mul_left hp he)
  apply (List.perm_ext_iff_of_nodup nodup1 nodup2).mpr
  intro j
  constructor
  · intro h
    obtain ⟨hr,hd⟩ := List.mem_filter.mp h
    rcases _root_.of_decide_eq_true hd with ⟨q,hq⟩
    have hl := List.mem_range.mp hr
    rw [hq] at hl
    exact List.mem_map.mpr ⟨q,List.mem_range.mpr (Nat.lt_of_mul_lt_mul_left hl),hq.symm⟩
  · intro h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact List.mem_filter.mpr ⟨List.mem_range.mpr
      (Nat.mul_lt_mul_of_pos_left (List.mem_range.mp hq) hp),
      decide_eq_true (Nat.dvd_mul_right p q)⟩

/-- The prime-power character formula, stated as a difference of a
full period and the multiples of its prime. This form works for any p. -/
theorem trimmed_root_character (x : A) (p l d : Nat) (hp : 0<p) (hl : 0<l)
    (hx : IsExactRoot x (p*l))
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    sumR ((List.range (p*l)).filter (fun j => !(decide (p∣j)))) (fun j => x^(d*j)) =
      (if p*l∣d then ((p*l:Nat):A) else 0)-(if l∣d then (l:A) else 0) := by
  have ha := all_root_character x (p*l) d (Nat.mul_pos hp hl) hx dom
  have hb := all_root_character (x^p) l d hl (root_power_block x p l hp hx) dom
  have hsplit := sumR_filter_split (List.range (p*l)) (fun j => x^(d*j)) (fun j => decide (p∣j))
  have hm := sumR_perm (multiples_list p l hp) (fun j => x^(d*j))
  rw [sumR_map] at hm
  have he : (fun j : Nat => x^(d*(p*j)))=(fun j => (x^p)^(d*j)) := by
    funext j
    rw [pow_power]
    exact congrArg (fun n : Nat => x^n) (by grind)
  rw [he,hb] at hm
  rw [ha,hm] at hsplit
  grind


def unitIndices (n : Nat) : List Nat :=
  (List.range n).filter (fun i => decide (Nat.Coprime i n))

def primitiveChar (x : A) (n d : Nat) : A :=
  sumR (unitIndices n) (fun u => x^(d*u))

theorem sumR_zero (li : List Nat) : sumR li (fun _ => (0:A))=0 := by
  induction li with
  | nil => rfl
  | cons i li ih =>
    change 0+sumR li (fun _ => (0:A))=0
    rw [ih]
    grind

theorem sumR_all_zero (li : List Nat) (f : Nat → A)
    (h : ∀ i∈li, f i=0) : sumR li f=0 := by
  rw [sumR_congr li f (fun _ => 0) h,sumR_zero]

theorem sumR_swap_lists (li lj : List Nat) (f : Nat → Nat → A) :
    sumR li (fun i => sumR lj (f i)) = sumR lj (fun j => sumR li (fun i => f i j)) := by
  induction li with
  | nil => change 0=sumR lj (fun _ => (0:A)); rw [sumR_zero]
  | cons i li ih =>
    change sumR lj (f i)+sumR li (fun i => sumR lj (f i)) =
      sumR lj (fun j => f i j+sumR li (fun i => f i j))
    rw [sumR_add,ih]

theorem horner_sumR (x : A) (f : Coeff) (B : Nat) :
    horner x f B=sumR (List.range B) (fun i => (f i:A)*x^i) := by
  induction B generalizing f with
  | zero => rfl
  | succ B ih =>
    rw [List.range_succ_eq_map]
    change (f 0:A)+x*horner x (tail f) B =
      (f 0:A)*x^0+sumR ((List.range B).map Nat.succ) (fun i => (f i:A)*x^i)
    rw [Semiring.pow_zero,Semiring.mul_one,ih,sumR_map,← sumR_mul]
    congr 1
    apply sumR_congr
    intro i _
    change x*((f (i+1):A)*x^i)=(f (i+1):A)*x^(i+1)
    rw [Semiring.pow_succ]
    grind

theorem unit_positive (n u : Nat) (hn : 1<n) (hu : u∈unitIndices n) :
    0<u ∧ Nat.Coprime u n := by
  have hc := _root_.of_decide_eq_true (List.mem_filter.mp hu).2
  refine ⟨?_,hc⟩
  by_cases hz : u=0
  · rw [hz] at hc
    have he : Nat.gcd 0 n=1 := hc
    rw [Nat.gcd_zero_left] at he
    omega
  · omega

/-- A vanishing integer polynomial supplies a zero trace at every test
exponent after including all coprime frequencies. The modulus is kept
inside the harmless nonnegative representative of the negative exponent. -/
theorem primitive_trace_relation (x : A) (n B : Nat) (hn : 1<n)
    (hx : x^n=1) (hInt : ∀ c : Int, c≠0 → (c:A)≠0)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Coeff) (hB : Upper f B) (hz : ZeroAt x f) (t : Nat) :
    sumR (List.range B) (fun i => (f i:A)*primitiveChar x n (i+(n-t%n)))=0 := by
  let d := n-t%n
  have hrow (u : Nat) (hu : u∈unitIndices n) :
      sumR (List.range B) (fun i => (f i:A)*x^((i+d)*u))=0 := by
    obtain ⟨hup,huc⟩ := unit_positive n u hn hu
    have hv := coprime_root_transfer x n (by omega) hx hInt dom u hup huc f hz
    have hEval := zeroAt_bound (x^u) f B hB hv
    rw [horner_sumR] at hEval
    have hterm (i : Nat) :
        (f i:A)*x^((i+d)*u) = x^(d*u)*((f i:A)*(x^u)^i) := by
      rw [Nat.add_mul,Semiring.pow_add,pow_power]
      rw [Nat.mul_comm u i]
      grind
    rw [sumR_congr _ _ _ (fun i _ => hterm i),sumR_mul,hEval]
    grind
  have htot : sumR (unitIndices n) (fun u =>
      sumR (List.range B) (fun i => (f i:A)*x^((i+d)*u)))=0 :=
    sumR_all_zero _ _ hrow
  rw [sumR_swap_lists] at htot
  have he (i : Nat) :
      sumR (unitIndices n) (fun u => (f i:A)*x^((i+d)*u)) =
        (f i:A)*primitiveChar x n (i+d) := by unfold primitiveChar; rw [sumR_mul]
  rwa [sumR_congr _ _ _ (fun j _ => he j)] at htot


theorem prime_dvd_mul {p a b : Nat} (hp : Prime p) (h : p∣a*b) : p∣a ∨ p∣b := by
  classical
  by_cases ha : p∣a
  · exact Or.inl ha
  · right
    apply Classical.byContradiction
    intro hb
    have hi : (p:Int)∣(a:Int)*(b:Int) := by
      rw [← Int.natCast_mul]
      exact Int.natCast_dvd_natCast.mpr h
    exact (noZeroDivisorsMod hp (fun q => ha (Int.natCast_dvd_natCast.mp q))
      (fun q => hb (Int.natCast_dvd_natCast.mp q))) hi

theorem prime_dvd_pow {p a : Nat} (hp : Prime p) (k : Nat) (h : p∣a^k) : p∣a := by
  induction k with
  | zero =>
    rw [Nat.pow_zero] at h
    have h1 := Nat.eq_one_of_dvd_one h
    have hp1 := hp.1
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    exact (prime_dvd_mul hp h).elim ih id

theorem prime_power_units (p a j : Nat) (hp : Prime p) :
    Nat.Coprime j (p^(a+1)) ↔ ¬p∣j := by
  have hp1 := hp.1
  have ppos : 0<p := by omega
  constructor
  · intro hc hd
    have hh : p∣p^(a+1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
    exact (Nat.not_coprime_of_dvd_of_dvd hp1 hd hh) hc
  · intro h
    change Nat.gcd j (p^(a+1))=1
    let g := Nat.gcd j (p^(a+1))
    have hg : g∣p^(a+1) := Nat.gcd_dvd_right _ _
    have hpos : 0<g := Nat.pos_of_dvd_of_pos hg (Nat.pow_pos ppos)
    by_cases eq : g=1
    · exact eq
    · obtain ⟨l,hl,hld⟩ := has_prime_divisor g (by omega)
      have hpD : l∣p := prime_dvd_pow hl _ (Nat.dvd_trans hld hg)
      have he : l=p := (hp.2 l hpD).resolve_left (by have hh := hl.1; omega)
      have hh : l∣j := Nat.dvd_trans hld (Nat.gcd_dvd_left _ _)
      rw [he] at hh
      exact False.elim (h hh)

theorem prime_power_character (x : A) (p a d : Nat) (hp : Prime p)
    (hx : IsExactRoot x (p^(a+1))) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    primitiveChar x (p^(a+1)) d =
    (if p^(a+1)∣d then ((p^(a+1):Nat):A) else 0) -
      (if p^a∣d then ((p^a:Nat):A) else 0) := by
  have pp : 0<p := by have := hp.1; omega
  have he : p^(a+1)=p*p^a := by rw [Nat.pow_succ,Nat.mul_comm]
  have hh : IsExactRoot x (p*p^a) := he ▸ hx
  have H := trimmed_root_character x p (p^a) d pp (Nat.pow_pos pp) hh dom
  unfold primitiveChar unitIndices
  rw [he]
  have hfilters : (fun j => decide (Nat.Coprime j (p*p^a)))=
      (fun j => !(decide (p∣j))) := by
    funext j
    have h := prime_power_units p a j hp
    rw [he] at h
    by_cases h' : p∣j
    · have H' : ¬ Nat.Coprime j (p*p^a) := fun q => (h.mp q) h'
      simp [h',H']
    · have H' : Nat.Coprime j (p*p^a) := h.mpr h'
      simp [h']; exact H'
  rw [hfilters]
  exact H

end A401089.RootCharacterSum
