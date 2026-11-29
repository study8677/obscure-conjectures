/-!
# Proof of Mikhail Kurkov's Conjecture for OEIS A278528 (Flavius Josephus Sieve)

This standalone pure Lean 4 file (zero `sorry`, zero `native_decide`, zero external dependencies)
completely proves Mikhail Kurkov's May 19, 2025 conjecture on OEIS A278528:

> **Conjecture (OEIS A278528, Mikhail Kurkov, May 19, 2025).**
> Let $a(n)$ be the round in which $n \ge 1$ is removed in the Flavius Josephus sieve
> (OEIS A000960), or $0$ if $n$ is never removed.
> Start with $A := n$, $B := n - 1$, $C := 0$, $m := 0$, and until $A = B$ consecutively apply
> $$m := m + 1, \quad C := A - B, \quad A := |A - m - (A \bmod m)|, \quad B := |B - m - (B \bmod m)|.$$
> Then the loop terminates and $a(n) = [C > 0] \cdot C$.

We prove the **stronger signed classification theorem**:
1. **Literal list-sieve equivalence**: Starting from `[1, 2, ..., N]` ($N \ge n$) and removing
   every $(r+1)$-st remaining element at round $r = 1, 2, \dots$, we track the exact 1-based
   position $x_r$ of $n$ before round $r$.
2. **Exact invariant of Kurkov's iteration**: While $x_m > m$, after step $m \ge 1$ we have
   $$A_m = m(x_m - m), \qquad B_m = m(x_m - m - 1).$$
3. **Complete signed classification and exact stopping time**:
   - If $n$ is eliminated in round $r \ge 1$ of the Flavius sieve, Kurkov's loop terminates
     at exact step $T = r + 1$ with $C_T = +r$ (so $[C_T > 0]\cdot C_T = r = a(n)$).
   - If $n$ survives forever as the $k$-th term of OEIS A000960 ($k \ge 1$), Kurkov's loop
     terminates at exact step $T = k + 1$ with $C_T = -k$ (so $[C_T > 0]\cdot C_T = 0 = a(n)$).
-/

namespace OEISA278528

/-! ## Section 1: Literal List-Based Flavius Josephus Sieve (OEIS A000960 & A278528) -/

/-- Helper that traverses a list starting at 1-based position `idx` and drops elements
    whose position is divisible by `step`. -/
def keepNonMultiplesAux (step : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | idx, x :: xs =>
    if idx % step = 0 then keepNonMultiplesAux step (idx + 1) xs
    else x :: keepNonMultiplesAux step (idx + 1) xs

/-- Remove every `step`-th element (1-based) from `L`. -/
def removeEvery (step : Nat) (L : List Nat) : List Nat :=
  keepNonMultiplesAux step 1 L

/-- The list of elements remaining from `[1, 2, ..., N]` after `r` rounds of the Flavius sieve:
    round `0` is `[1, ..., N]`, and round `r + 1` removes every `(r + 2)`-th remaining element. -/
def flaviusList (N : Nat) : Nat → List Nat
  | 0 => List.range' 1 N
  | r + 1 => removeEvery (r + 2) (flaviusList N r)

theorem keepNonMultiplesAux_append (step idx : Nat) (xs ys : List Nat) :
    keepNonMultiplesAux step idx (xs ++ ys) =
      keepNonMultiplesAux step idx xs ++ keepNonMultiplesAux step (idx + xs.length) ys := by
  induction xs generalizing idx with
  | nil => simp [keepNonMultiplesAux]
  | cons x xs ih =>
    simp only [List.cons_append, keepNonMultiplesAux, List.length_cons]
    have hidx : idx + 1 + xs.length = idx + (xs.length + 1) := by omega
    split
    · rw [ih (idx + 1), hidx]
    · rw [List.cons_append, ih (idx + 1), hidx]

theorem mem_of_mem_keepNonMultiplesAux {step idx a : Nat} {xs : List Nat}
    (h : a ∈ keepNonMultiplesAux step idx xs) : a ∈ xs := by
  induction xs generalizing idx with
  | nil => simp [keepNonMultiplesAux] at h
  | cons x xs ih =>
    simp only [keepNonMultiplesAux] at h
    split at h
    · exact List.mem_cons_of_mem x (ih h)
    · cases List.mem_cons.mp h with
      | inl heq => exact heq ▸ List.mem_cons_self
      | inr hmem => exact List.mem_cons_of_mem x (ih hmem)

theorem mem_of_mem_removeEvery {step a : Nat} {L : List Nat}
    (h : a ∈ removeEvery step L) : a ∈ L :=
  mem_of_mem_keepNonMultiplesAux h

theorem mem_flaviusList_mono {N a r₁ r₂ : Nat} (hle : r₁ ≤ r₂)
    (h : a ∈ flaviusList N r₂) : a ∈ flaviusList N r₁ := by
  induction hle with
  | refl => exact h
  | @step m _ ih => exact ih (mem_of_mem_removeEvery h)

/-- Helper arithmetic lemma for counting multiples of `step` in a single step. -/
private theorem div_step_indicator {step idx : Nat} (hstep : 0 < step) (hidx : 1 ≤ idx) :
    idx / step = (idx - 1) / step + (if idx % step = 0 then 1 else 0) := by
  let q := (idx - 1) / step
  let r := (idx - 1) % step
  have hdiv : idx - 1 = step * q + r := (Nat.div_add_mod (idx - 1) step).symm
  have hlt : r < step := Nat.mod_lt (idx - 1) hstep
  by_cases hrem : r + 1 = step
  · have hmul : idx = (q + 1) * step := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q step]
      omega
    have hmod0 : idx % step = 0 := by
      calc idx % step = ((q + 1) * step) % step := by rw [hmul]
        _ = 0 := Nat.mul_mod_left _ _
    have hq : idx / step = q + 1 := by
      calc idx / step = ((q + 1) * step) / step := by rw [hmul]
        _ = q + 1 := Nat.mul_div_cancel _ hstep
    simp only [hmod0, ↓reduceIte]
    exact hq
  · have hlt2 : r + 1 < step := by omega
    have hrepr : idx = (r + 1) + step * q := by omega
    have hmod_ne : idx % step ≠ 0 := by
      have hm : idx % step = r + 1 := by
        calc idx % step = ((r + 1) + step * q) % step := by rw [hrepr]
          _ = (r + 1) % step := Nat.add_mul_mod_self_left _ _ _
          _ = r + 1 := Nat.mod_eq_of_lt hlt2
      omega
    have hq : idx / step = q := by
      calc idx / step = ((r + 1) + step * q) / step := by rw [hrepr]
        _ = (r + 1) / step + q := Nat.add_mul_div_left _ _ hstep
        _ = 0 + q := by rw [Nat.div_eq_of_lt hlt2]
        _ = q := Nat.zero_add _
    simp only [hmod_ne, ↓reduceIte, Nat.add_zero]
    exact hq

/-- Exact length of `keepNonMultiplesAux step idx xs` when `step > 0` and `idx ≥ 1`. -/
theorem length_keepNonMultiplesAux {step idx : Nat} (hstep : 0 < step) (hidx : 1 ≤ idx)
    (xs : List Nat) :
    (keepNonMultiplesAux step idx xs).length + (idx + xs.length - 1) / step =
      xs.length + (idx - 1) / step := by
  induction xs generalizing idx with
  | nil => simp [keepNonMultiplesAux]
  | cons x xs ih =>
    simp only [keepNonMultiplesAux, List.length_cons]
    have hstep1 := div_step_indicator hstep hidx
    have ih1 := ih (by omega : 1 ≤ idx + 1)
    have harg : idx + 1 + xs.length - 1 = idx + (xs.length + 1) - 1 := by omega
    have harg2 : idx + 1 - 1 = idx := by omega
    rw [harg, harg2] at ih1
    split
    · rename_i hmod
      simp only [hmod, ↓reduceIte] at hstep1
      omega
    · rename_i hmod
      simp only [hmod, ↓reduceIte] at hstep1
      simp only [List.length_cons]
      omega

theorem length_removeEvery {step : Nat} (hstep : 0 < step) (L : List Nat) :
    (removeEvery step L).length = L.length - L.length / step := by
  have h := length_keepNonMultiplesAux hstep (by omega : 1 ≤ 1) L
  have h0 : (1 - 1) / step = 0 := by simp
  have h1 : 1 + L.length - 1 = L.length := by omega
  rw [h0, h1] at h
  unfold removeEvery
  omega

/-- If `x ≥ 1` and `x % step ≠ 0`, then `(x - 1) / step = x / step`. -/
private theorem div_pred_of_mod_ne_zero {x step : Nat} (hx : 1 ≤ x) (hstep : 0 < step)
    (hmod : x % step ≠ 0) : (x - 1) / step = x / step := by
  have h := div_step_indicator hstep hx
  simp only [hmod, ↓reduceIte, Nat.add_zero] at h
  exact h.symm

/-- Predicate asserting that `n` occurs uniquely in `L` at 1-based position `x`
    (i.e. `L = pre ++ n :: suf` with `n ∉ pre`, `n ∉ suf`, and `pre.length + 1 = x`). -/
def AtPos (L : List Nat) (n x : Nat) : Prop :=
  ∃ pre suf : List Nat, L = pre ++ n :: suf ∧ n ∉ pre ∧ n ∉ suf ∧ pre.length + 1 = x

theorem atPos_mem {L : List Nat} {n x : Nat} (h : AtPos L n x) : n ∈ L := by
  rcases h with ⟨pre, suf, rfl, _, _, _⟩
  simp

theorem atPos_getElem? {L : List Nat} {n x : Nat} (h : AtPos L n x) :
    L[x - 1]? = some n := by
  rcases h with ⟨pre, suf, rfl, _, _, hlen⟩
  have hx : x - 1 = pre.length := by omega
  rw [hx]
  simp

theorem atPos_range' {N n : Nat} (hn : 1 ≤ n) (hle : n ≤ N) :
    AtPos (List.range' 1 N) n n := by
  refine ⟨List.range' 1 (n - 1), List.range' (n + 1) (N - n), ?_, ?_, ?_, ?_⟩
  · have hsplit : (n - 1) + (1 + (N - n)) = N := by omega
    calc List.range' 1 N
        = List.range' 1 ((n - 1) + (1 + (N - n))) := by rw [hsplit]
      _ = List.range' 1 (n - 1) ++ List.range' (1 + 1 * (n - 1)) (1 + (N - n)) :=
            List.range'_append.symm
      _ = List.range' 1 (n - 1) ++ List.range' n (1 + (N - n)) := by
            have h1 : 1 + 1 * (n - 1) = n := by omega
            rw [h1]
      _ = List.range' 1 (n - 1) ++ n :: List.range' (n + 1) (N - n) := by
            have h2 : 1 + (N - n) = (N - n) + 1 := by omega
            rw [h2]
            simp [List.range']
  · intro hmem
    rw [List.mem_range'] at hmem
    rcases hmem with ⟨i, hi, hval⟩
    omega
  · intro hmem
    rw [List.mem_range'] at hmem
    rcases hmem with ⟨i, hi, hval⟩
    omega
  · simp; omega

theorem atPos_removeEvery_elim {L : List Nat} {n x step : Nat}
    (hpos : AtPos L n x) (hmod : x % step = 0) :
    n ∉ removeEvery step L := by
  rcases hpos with ⟨pre, suf, rfl, hpre, hsuf, hlen⟩
  unfold removeEvery
  rw [keepNonMultiplesAux_append]
  have h1 : 1 + pre.length = x := by omega
  rw [h1]
  simp only [keepNonMultiplesAux, hmod, ↓reduceIte, List.mem_append]
  intro hmem
  cases hmem with
  | inl hl => exact hpre (mem_of_mem_keepNonMultiplesAux hl)
  | inr hr => exact hsuf (mem_of_mem_keepNonMultiplesAux hr)

theorem atPos_removeEvery_survive {L : List Nat} {n x step : Nat}
    (hpos : AtPos L n x) (hstep : 0 < step) (hmod : x % step ≠ 0) :
    AtPos (removeEvery step L) n (x - x / step) := by
  rcases hpos with ⟨pre, suf, rfl, hpre, hsuf, hlen⟩
  refine ⟨keepNonMultiplesAux step 1 pre, keepNonMultiplesAux step (x + 1) suf, ?_, ?_, ?_, ?_⟩
  · unfold removeEvery
    rw [keepNonMultiplesAux_append]
    have h1 : 1 + pre.length = x := by omega
    rw [h1]
    simp [keepNonMultiplesAux, hmod]
  · intro hmem; exact hpre (mem_of_mem_keepNonMultiplesAux hmem)
  · intro hmem; exact hsuf (mem_of_mem_keepNonMultiplesAux hmem)
  · have hlen' : (keepNonMultiplesAux step 1 pre).length = pre.length - pre.length / step :=
      length_removeEvery hstep pre
    have hpre_eq : pre.length = x - 1 := by omega
    have hdiv : pre.length / step = x / step := by
      rw [hpre_eq]
      exact div_pred_of_mod_ne_zero (by omega) hstep hmod
    have hle : x / step ≤ pre.length := by
      rw [← hdiv]
      exact Nat.div_le_self _ _
    omega

/-! ## Section 2: Position Recurrence and Equivalence with the Literal Flavius Sieve -/

/-- Complete outcome of an integer `n ≥ 1` in the Flavius sieve:
    either eliminated in a specific round `r ≥ 1`, or surviving forever at 1-based rank `k ≥ 1`
    in OEIS A000960. -/
inductive SieveOutcome where
  | eliminated (round : Nat)
  | survivor (rank : Nat)
  deriving DecidableEq, Repr

/-- Exact forward position recurrence tracking an element at 1-based position `x` entering
    round `r` (where every `(r + 1)`-st element is removed). -/
def flaviusClassifyAux (x r : Nat) : SieveOutcome :=
  if hle : x ≤ r then
    .survivor x
  else if x % (r + 1) = 0 then
    .eliminated r
  else
    flaviusClassifyAux (x - x / (r + 1)) (r + 1)
termination_by x - r
decreasing_by
  have hge : r + 1 ≤ x := by omega
  have hq : 1 ≤ x / (r + 1) := Nat.div_pos hge (Nat.succ_pos r)
  omega

/-- Classification of `n ≥ 1` in the Flavius sieve. -/
def flaviusClassify (n : Nat) : SieveOutcome :=
  flaviusClassifyAux n 1

/-- OEIS A278528: the round in which `n` is removed in the Flavius sieve, or `0` if never removed. -/
def flaviusRound (n : Nat) : Nat :=
  match flaviusClassify n with
  | .eliminated r => r
  | .survivor _ => 0

/-- Signed classification: `+r` if eliminated in round `r`, and `-k` if the `k`-th survivor. -/
def flaviusSigned (n : Nat) : Int :=
  match flaviusClassify n with
  | .eliminated r => (r : Int)
  | .survivor k => -(k : Int)

/-- If `n` is at 1-based position `x` entering round `r` with `1 ≤ x ≤ r`,
    then `n` remains at 1-based position `x` after ALL subsequent rounds. -/
theorem atPos_survives_forever {N n x r : Nat}
    (hpos : AtPos (flaviusList N (r - 1)) n x) (hr : 1 ≤ r) (hx : 1 ≤ x) (hle : x ≤ r) :
    ∀ j : Nat, r - 1 ≤ j → AtPos (flaviusList N j) n x := by
  intro j hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction d with
  | zero => simpa using hpos
  | succ d ih =>
    have hstep_pos : 0 < (r - 1 + d) + 2 := by omega
    have hlt : x < (r - 1 + d) + 2 := by omega
    have hmod : x % ((r - 1 + d) + 2) ≠ 0 := by
      rw [Nat.mod_eq_of_lt hlt]; omega
    have hdiv : x / ((r - 1 + d) + 2) = 0 := Nat.div_eq_of_lt hlt
    have hnext := atPos_removeEvery_survive ih hstep_pos hmod
    rw [hdiv, Nat.sub_zero] at hnext
    simpa [flaviusList, Nat.add_assoc] using hnext

/-- Key lower bound on the next position after surviving round `r`:
    if `x > r` and `(r + 1) ∤ x`, then `x - x / (r + 1) ≥ r + 1`. -/
private theorem next_pos_ge {x r : Nat} (hgt : r < x) (hmod : x % (r + 1) ≠ 0) :
    r + 1 ≤ x - x / (r + 1) := by
  have hge : r + 1 ≤ x := by omega
  have hq : 1 ≤ x / (r + 1) := Nat.div_pos hge (Nat.succ_pos r)
  have hdiv_mod := Nat.div_add_mod x (r + 1)
  have hmul : (r + 1) * (x / (r + 1)) = r * (x / (r + 1)) + x / (r + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  have hrq : r ≤ r * (x / (r + 1)) := Nat.le_mul_of_pos_right r hq
  omega

/-- Inductive link between `flaviusClassifyAux x r` and the literal list sieve `flaviusList N`. -/
theorem flaviusClassifyAux_spec {N n : Nat} :
    ∀ (x r : Nat), 1 ≤ r → r ≤ x → AtPos (flaviusList N (r - 1)) n x →
      match flaviusClassifyAux x r with
      | .eliminated r₀ =>
        r ≤ r₀ ∧ (∀ j, j < r₀ → n ∈ flaviusList N j) ∧ n ∉ flaviusList N r₀
      | .survivor k =>
        1 ≤ k ∧ (∀ j, n ∈ flaviusList N j) ∧ (∀ j, k - 1 ≤ j → (flaviusList N j)[k - 1]? = some n) := by
  intro x r
  induction x, r using flaviusClassifyAux.induct with
  | case1 x r hle =>
    intro hr hrx hpos
    unfold flaviusClassifyAux
    simp only [hle, ↓reduceDIte]
    have hxr : x = r := by omega
    have hfor := atPos_survives_forever hpos hr (by omega) hle
    refine ⟨by omega, ?_, ?_⟩
    · intro j
      by_cases hjm : r - 1 ≤ j
      · exact atPos_mem (hfor j hjm)
      · exact mem_flaviusList_mono (by omega) (atPos_mem hpos)
    · intro j hj
      have hjm : r - 1 ≤ j := by omega
      exact atPos_getElem? (hfor j hjm)
  | case2 x r hnotle hmod =>
    intro hr _ hpos
    unfold flaviusClassifyAux
    simp only [hnotle, hmod, ↓reduceDIte, ↓reduceIte]
    refine ⟨Nat.le_refl r, ?_, ?_⟩
    · intro j hj
      exact mem_flaviusList_mono (by omega : j ≤ r - 1) (atPos_mem hpos)
    · have hEq : flaviusList N r = removeEvery (r + 1) (flaviusList N (r - 1)) := by
        cases r with
        | zero => omega
        | succ r' => rfl
      rw [hEq]
      exact atPos_removeEvery_elim hpos hmod
  | case3 x r hnotle hmod ih =>
    intro hr _ hpos
    unfold flaviusClassifyAux
    simp only [hnotle, hmod, ↓reduceDIte, ↓reduceIte]
    have hx' : r + 1 ≤ x - x / (r + 1) := next_pos_ge (by omega) hmod
    have hEq : flaviusList N r = removeEvery (r + 1) (flaviusList N (r - 1)) := by
      cases r with
      | zero => omega
      | succ r' => rfl
    have hpos' : AtPos (flaviusList N r) n (x - x / (r + 1)) := by
      rw [hEq]
      exact atPos_removeEvery_survive hpos (Nat.succ_pos r) hmod
    have hrec := ih (by omega) hx' hpos'
    cases hcls : flaviusClassifyAux (x - x / (r + 1)) (r + 1) with
    | eliminated r₀ =>
      rw [hcls] at hrec
      exact ⟨by omega, hrec.2.1, hrec.2.2⟩
    | survivor k =>
      rw [hcls] at hrec
      exact hrec

/-- Complete equivalence between `flaviusClassify n` and the literal Flavius sieve `flaviusList N`. -/
theorem flaviusClassify_spec {N n : Nat} (hn : 1 ≤ n) (hle : n ≤ N) :
    match flaviusClassify n with
    | .eliminated r =>
      1 ≤ r ∧ (∀ j, j < r → n ∈ flaviusList N j) ∧ (∀ j, r ≤ j → n ∉ flaviusList N j)
    | .survivor k =>
      1 ≤ k ∧ (∀ j, n ∈ flaviusList N j) ∧ (∀ j, k - 1 ≤ j → (flaviusList N j)[k - 1]? = some n) := by
  have h := flaviusClassifyAux_spec (N := N) (n := n) n 1 (Nat.le_refl 1) hn (atPos_range' hn hle)
  unfold flaviusClassify
  cases hcls : flaviusClassifyAux n 1 with
  | eliminated r =>
    rw [hcls] at h
    refine ⟨h.1, h.2.1, ?_⟩
    intro j hj hmem
    exact h.2.2 (mem_flaviusList_mono hj hmem)
  | survivor k =>
    rw [hcls] at h
    exact h

/-! ## Section 3: Verbatim Formalization of Mikhail Kurkov's Algorithm (OEIS A278528) -/

/-- State of Kurkov's iterative algorithm: `(A, B, C, m)`. -/
structure KurkovState where
  A : Int
  B : Int
  C : Int
  m : Nat
  deriving DecidableEq, Repr

/-- Initial state for `n ≥ 1`: `A := n, B := n - 1, C := 0, m := 0`. -/
def kurkovInit (n : Nat) : KurkovState :=
  { A := (n : Int), B := (n : Int) - 1, C := 0, m := 0 }

/-- Verbatim single iteration of Kurkov's loop (OEIS A278528, May 19, 2025):
    `m := m + 1; C := A - B; A := |A - m - (A mod m)|; B := |B - m - (B mod m)|`. -/
def kurkovStep (s : KurkovState) : KurkovState :=
  let m' : Nat := s.m + 1
  let mZ : Int := (m' : Int)
  let C' : Int := s.A - s.B
  let A' : Int := ↑(Int.natAbs (s.A - mZ - s.A % mZ))
  let B' : Int := ↑(Int.natAbs (s.B - mZ - s.B % mZ))
  { A := A', B := B', C := C', m := m' }

/-- State after `t` applications of `kurkovStep` starting from `s`. -/
def kurkovIter : Nat → KurkovState → KurkovState
  | 0, s => s
  | t + 1, s => kurkovIter t (kurkovStep s)

theorem kurkovIter_add (t₁ t₂ : Nat) (s : KurkovState) :
    kurkovIter (t₁ + t₂) s = kurkovIter t₂ (kurkovIter t₁ s) := by
  induction t₁ generalizing s with
  | zero => simp [kurkovIter]
  | succ t₁ ih =>
    rw [Nat.succ_add]
    exact ih (kurkovStep s)

/-- Every state visited by Kurkov's iteration starting from `n ≥ 1` has `A ≥ 0`, `B ≥ 0`,
    and `m = t`, ensuring `A mod m` and `B mod m` are unambiguously the standard nonnegative
    remainders under all conventions (Euclidean, floored, or truncated). -/
theorem kurkovIter_nonneg (n : Nat) (hn : 1 ≤ n) :
    ∀ t : Nat,
      0 ≤ (kurkovIter t (kurkovInit n)).A ∧
      0 ≤ (kurkovIter t (kurkovInit n)).B ∧
      (kurkovIter t (kurkovInit n)).m = t := by
  have hgen : ∀ (t : Nat) (s : KurkovState), 0 ≤ s.A → 0 ≤ s.B →
      0 ≤ (kurkovIter t s).A ∧ 0 ≤ (kurkovIter t s).B ∧ (kurkovIter t s).m = s.m + t := by
    intro t
    induction t with
    | zero =>
      intro s hA hB
      exact ⟨hA, hB, by simp [kurkovIter]⟩
    | succ t ih =>
      intro s _ _
      have hA' : 0 ≤ (kurkovStep s).A := Int.natCast_nonneg _
      have hB' : 0 ≤ (kurkovStep s).B := Int.natCast_nonneg _
      have hrec := ih (kurkovStep s) hA' hB'
      refine ⟨hrec.1, hrec.2.1, ?_⟩
      change (kurkovIter t (kurkovStep s)).m = s.m + (t + 1)
      rw [hrec.2.2]
      change s.m + 1 + t = s.m + (t + 1)
      omega
  intro t
  have h := hgen t (kurkovInit n) (by simp [kurkovInit]) (by simp [kurkovInit]; omega)
  simpa [kurkovInit] using h

/-- Iverson-bracket output `[C > 0] * C` from OEIS A278528. -/
def kurkovOutput (C : Int) : Int :=
  if C > 0 then C else 0

/-- Exact stopping-time predicate: `T` is the first iteration where `A = B`. -/
def HaltsAt (s : KurkovState) (T : Nat) : Prop :=
  (∀ t, t < T → (kurkovIter t s).A ≠ (kurkovIter t s).B) ∧
    (kurkovIter T s).A = (kurkovIter T s).B

theorem haltsAt_unique {s : KurkovState} {T₁ T₂ : Nat}
    (h₁ : HaltsAt s T₁) (h₂ : HaltsAt s T₂) : T₁ = T₂ := by
  rcases h₁ with ⟨hne₁, heq₁⟩
  rcases h₂ with ⟨hne₂, heq₂⟩
  rcases Nat.lt_trichotomy T₁ T₂ with hlt | heq | hgt
  · exact False.elim (hne₂ T₁ hlt heq₁)
  · exact heq
  · exact False.elim (hne₁ T₂ hgt heq₂)

/-- Step-shift lemma for `HaltsAt`: if `s.A ≠ s.B`, then `s` halts at `T + 1` iff
    `kurkovStep s` halts at `T`. -/
theorem haltsAt_succ_of_ne {s : KurkovState} {T : Nat}
    (hne : s.A ≠ s.B) (h : HaltsAt (kurkovStep s) T) : HaltsAt s (T + 1) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    cases t with
    | zero => exact hne
    | succ t' => exact h.1 t' (by omega)
  · exact h.2

/-! ## Section 4: Key Arithmetic & Euclidean Division Lemmas for Kurkov's Step -/

/-- Exact evaluation of `|z - k - (z mod k)|` for `z : Nat` (cast to `Int`) and `k ≥ 1`:
    it equals `k` if `z < k`, and `k * (z / k - 1)` if `z ≥ k`. -/
theorem kurkovMap_nat (z k : Nat) (hk : 1 ≤ k) :
    (↑(Int.natAbs ((z : Int) - (k : Int) - (z : Int) % (k : Int))) : Int) =
      if z < k then (k : Int) else ((k * (z / k - 1) : Nat) : Int) := by
  have hkpos : 0 < k := by omega
  have hmod_cast : (z : Int) % (k : Int) = ((z % k : Nat) : Int) := rfl
  have hdiv_mod : k * (z / k) + z % k = z := Nat.div_add_mod z k
  rw [hmod_cast]
  split
  · rename_i hlt
    have hrem : z % k = z := Nat.mod_eq_of_lt hlt
    rw [hrem]
    have hsub : (z : Int) - (k : Int) - (z : Int) = -(k : Int) := by omega
    rw [hsub]
    simp
  · rename_i hnotlt
    have hge : k ≤ z := by omega
    have hq1 : 1 ≤ z / k := Nat.div_pos hge hkpos
    have hmul : k * (z / k) = k * (z / k - 1) + k := by
      have hqeq : z / k = (z / k - 1) + 1 := by omega
      calc k * (z / k) = k * ((z / k - 1) + 1) := by rw [← hqeq]
        _ = k * (z / k - 1) + k * 1 := Nat.mul_add _ _ _
        _ = k * (z / k - 1) + k := by rw [Nat.mul_one]
    have hsub : (z : Int) - (k : Int) - ((z % k : Nat) : Int) = ((k * (z / k - 1) : Nat) : Int) := by
      omega
    rw [hsub, Int.natAbs_natCast]

/-- Helper: exact quotient `(q * d + r) / d = q` when `r < d`. -/
private theorem nat_div_of_mul_add {q d r : Nat} (hr : r < d) :
    (q * d + r) / d = q := by
  have hd : 0 < d := by omega
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hr, Nat.zero_add]

/-- Helper: `m * (a + 1) = m * a + m` phrased for subtraction `a = t - 1`. -/
private theorem mul_sub_one_add {m t : Nat} (ht : 1 ≤ t) :
    m * t = m * (t - 1) + m := by
  have h : t = (t - 1) + 1 := by omega
  calc m * t = m * ((t - 1) + 1) := by rw [← h]
    _ = m * (t - 1) + m * 1 := Nat.mul_add _ _ _
    _ = m * (t - 1) + m := by rw [Nat.mul_one]

/-- Helper: `(t - 1) * d + d = t * d` when `1 ≤ t`. -/
private theorem sub_one_mul_add {t d : Nat} (ht : 1 ≤ t) :
    t * d = (t - 1) * d + d := by
  have h : t = (t - 1) + 1 := by omega
  calc t * d = ((t - 1) + 1) * d := by rw [← h]
    _ = (t - 1) * d + 1 * d := Nat.add_mul _ _ _
    _ = (t - 1) * d + d := by rw [Nat.one_mul]

/-- Core Euclidean decomposition of `A_m = m * (x - m)` modulo `m + 1`:
    writing `x = q * (m + 1) + r` with `0 ≤ r ≤ m` and `y = x - q = m * q + r`,
    we have `m * (x - m) = (y - m) * (m + 1) + (m - r)`. -/
theorem decomp_A {m x : Nat} (hx : m < x) :
    m ≤ x - x / (m + 1) ∧
      m * (x - m) = (x - x / (m + 1) - m) * (m + 1) + (m - x % (m + 1)) := by
  have hdm : (m + 1) * (x / (m + 1)) + x % (m + 1) = x := Nat.div_add_mod x (m + 1)
  have hr : x % (m + 1) ≤ m := by
    have hlt : x % (m + 1) < m + 1 := Nat.mod_lt x (Nat.succ_pos m)
    omega
  have hq : 1 ≤ x / (m + 1) := Nat.div_pos (by omega) (Nat.succ_pos m)
  have hmq : (m + 1) * (x / (m + 1)) = m * (x / (m + 1)) + x / (m + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  have hy_eq : x - x / (m + 1) = m * (x / (m + 1)) + x % (m + 1) := by omega
  have hmy : m ≤ x - x / (m + 1) := by
    have : m ≤ m * (x / (m + 1)) := Nat.le_mul_of_pos_right m hq
    omega
  refine ⟨hmy, ?_⟩
  have h2 : m * (x - m) + m * m = m * x := by
    rw [← Nat.mul_add]; congr 1; omega
  have h3 : (x - x / (m + 1) - m) * (m + 1) + m * (m + 1) = (x - x / (m + 1)) * (m + 1) := by
    rw [← Nat.add_mul]; congr 1; omega
  have h4 : (x - x / (m + 1)) * (m + 1) = m * x + x % (m + 1) := by
    calc (x - x / (m + 1)) * (m + 1)
        = (m * (x / (m + 1)) + x % (m + 1)) * (m + 1) := by rw [hy_eq]
      _ = m * (x / (m + 1)) * (m + 1) + x % (m + 1) * (m + 1) := Nat.add_mul _ _ _
      _ = m * ((m + 1) * (x / (m + 1))) + (m * (x % (m + 1)) + x % (m + 1)) := by
            rw [Nat.mul_assoc, Nat.mul_comm (x / (m + 1)) (m + 1),
                Nat.mul_add, Nat.mul_one, Nat.mul_comm (x % (m + 1)) m]
      _ = m * ((m + 1) * (x / (m + 1)) + x % (m + 1)) + x % (m + 1) := by
            rw [Nat.mul_add, Nat.add_assoc]
      _ = m * x + x % (m + 1) := by rw [hdm]
  have h5 : m * (m + 1) = m * m + m := by rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Core Euclidean decomposition of `B_m = m * (x - m - 1)` modulo `m + 1` in the elimination
    case `r = 0`: `B_m = (y - m) * (m + 1)`. -/
theorem decomp_B_elim {m x : Nat} (hx : m < x) (hmod : x % (m + 1) = 0) :
    m * (x - m - 1) = (x - x / (m + 1) - m) * (m + 1) := by
  have hA := decomp_A hx
  rw [hmod, Nat.sub_zero] at hA
  have hdiff : m * (x - m) = m * (x - m - 1) + m := mul_sub_one_add (by omega)
  omega

/-- Core Euclidean decomposition of `B_m = m * (x - m - 1)` modulo `m + 1` in the survival
    case `1 ≤ r ≤ m`: `B_m = (y - (m + 1)) * (m + 1) + (m + 1 - r)`. -/
theorem decomp_B_survive {m x : Nat} (hx : m < x) (hmod : x % (m + 1) ≠ 0) :
    m + 1 ≤ x - x / (m + 1) ∧
      m * (x - m - 1) = (x - x / (m + 1) - (m + 1)) * (m + 1) + (m + 1 - x % (m + 1)) := by
  have hy : m + 1 ≤ x - x / (m + 1) := next_pos_ge hx hmod
  have hA := decomp_A hx
  have hr : x % (m + 1) ≤ m := by
    have hlt : x % (m + 1) < m + 1 := Nat.mod_lt x (Nat.succ_pos m)
    omega
  have hdiff : m * (x - m) = m * (x - m - 1) + m := mul_sub_one_add (by omega)
  have hmul_sub : (x - x / (m + 1) - m) * (m + 1) =
      (x - x / (m + 1) - (m + 1)) * (m + 1) + (m + 1) := by
    have h1 := sub_one_mul_add (t := x - x / (m + 1) - m) (d := m + 1) (by omega)
    have h2 : x - x / (m + 1) - m - 1 = x - x / (m + 1) - (m + 1) := by omega
    rw [h2] at h1
    exact h1
  refine ⟨hy, ?_⟩
  omega

/-! ## Section 5: Main Invariant, Exact Stopping Time, and Proof of Kurkov's Conjecture -/

/-- Exact invariant induction connecting `flaviusClassifyAux x m` to Kurkov's iteration
    starting from the state `(A = m(x - m), B = m(x - m - 1), C, m)` with `1 ≤ m < x`. -/
theorem kurkov_invariant :
    ∀ (x m : Nat) (C₀ : Int), 1 ≤ m → m < x →
      let s : KurkovState :=
        { A := ((m * (x - m) : Nat) : Int),
          B := ((m * (x - m - 1) : Nat) : Int),
          C := C₀,
          m := m }
      match flaviusClassifyAux x m with
      | .eliminated r =>
        m ≤ r ∧
          HaltsAt s (r + 1 - m) ∧
          (kurkovIter (r + 1 - m) s).C = (r : Int) ∧
          (kurkovIter (r + 1 - m) s).m = r + 1
      | .survivor k =>
        m < k ∧
          HaltsAt s (k + 1 - m) ∧
          (kurkovIter (k + 1 - m) s).C = -(k : Int) ∧
          (kurkovIter (k + 1 - m) s).m = k + 1 := by
  intro x m
  induction x, m using flaviusClassifyAux.induct with
  | case1 x m hle =>
    intro C₀ _ hx
    omega
  | case2 x m hnotle hmod =>
    -- Elimination at round `m`: `(m + 1) | x`.
    -- One Kurkov step moves from `m` to `m + 1`, sets `C = m`, and makes `A = B`!
    intro C₀ hm hx
    unfold flaviusClassifyAux
    simp only [hnotle, hmod, ↓reduceDIte, ↓reduceIte]
    let s : KurkovState :=
      { A := ((m * (x - m) : Nat) : Int),
        B := ((m * (x - m - 1) : Nat) : Int),
        C := C₀,
        m := m }
    have hdiff_nat : m * (x - m) = m * (x - m - 1) + m := mul_sub_one_add (by omega)
    have hC' : s.A - s.B = (m : Int) := by
      show ((m * (x - m) : Nat) : Int) - ((m * (x - m - 1) : Nat) : Int) = (m : Int)
      omega
    have hne : s.A ≠ s.B := by omega
    have hA_decomp := decomp_A hx
    have hB_eq := decomp_B_elim hx hmod
    rw [hmod, Nat.sub_zero] at hA_decomp
    have hmy : m ≤ x - x / (m + 1) := hA_decomp.1
    have hA_eq : m * (x - m) = (x - x / (m + 1) - m) * (m + 1) + m := hA_decomp.2
    have hA_div : m * (x - m) / (m + 1) = x - x / (m + 1) - m := by
      rw [hA_eq]; exact nat_div_of_mul_add (by omega)
    have hB_div : m * (x - m - 1) / (m + 1) = x - x / (m + 1) - m := by
      rw [hB_eq, Nat.mul_div_cancel _ (Nat.succ_pos m)]
    have hA_step : (kurkovStep s).A =
        if m * (x - m) < m + 1 then ((m + 1 : Nat) : Int)
        else (((m + 1) * ((x - x / (m + 1) - m) - 1) : Nat) : Int) := by
      simp only [kurkovStep, s]
      rw [kurkovMap_nat (m * (x - m)) (m + 1) (by omega), hA_div]
    have hB_step : (kurkovStep s).B =
        if m * (x - m - 1) < m + 1 then ((m + 1 : Nat) : Int)
        else (((m + 1) * ((x - x / (m + 1) - m) - 1) : Nat) : Int) := by
      simp only [kurkovStep, s]
      rw [kurkovMap_nat (m * (x - m - 1)) (m + 1) (by omega), hB_div]
    have hAB_eq : (kurkovStep s).A = (kurkovStep s).B := by
      rw [hA_step, hB_step]
      by_cases hym : x - x / (m + 1) = m
      · have hAlt : m * (x - m) < m + 1 := by
          rw [hA_eq, hym, Nat.sub_self, Nat.zero_mul, Nat.zero_add]; omega
        have hBlt : m * (x - m - 1) < m + 1 := by
          rw [hB_eq, hym, Nat.sub_self, Nat.zero_mul]; omega
        simp [hAlt, hBlt]
      · have hym1 : 1 ≤ x - x / (m + 1) - m := by omega
        have hge : m + 1 ≤ (x - x / (m + 1) - m) * (m + 1) :=
          Nat.le_mul_of_pos_left (m + 1) hym1
        have hAnlt : ¬ (m * (x - m) < m + 1) := by rw [hA_eq]; omega
        have hBnlt : ¬ (m * (x - m - 1) < m + 1) := by rw [hB_eq]; omega
        simp [hAnlt, hBnlt]
    have hT : m + 1 - m = 1 := by omega
    rw [hT]
    refine ⟨Nat.le_refl m, ?_, ?_, ?_⟩
    · exact haltsAt_succ_of_ne hne ⟨by intro t ht; omega, hAB_eq⟩
    · simp only [kurkovIter, kurkovStep]
      exact hC'
    · simp [kurkovIter, kurkovStep]
  | case3 x m hnotle hmod ih =>
    -- Survival past round `m`: `(m + 1) ∤ x`, new position `y = x - x / (m + 1) ≥ m + 1`.
    intro C₀ hm hx
    unfold flaviusClassifyAux
    simp only [hnotle, hmod, ↓reduceDIte, ↓reduceIte]
    let s : KurkovState :=
      { A := ((m * (x - m) : Nat) : Int),
        B := ((m * (x - m - 1) : Nat) : Int),
        C := C₀,
        m := m }
    have hdiff_nat : m * (x - m) = m * (x - m - 1) + m := mul_sub_one_add (by omega)
    have hne : s.A ≠ s.B := by
      show ((m * (x - m) : Nat) : Int) ≠ ((m * (x - m - 1) : Nat) : Int)
      omega
    have hr_lt : x % (m + 1) < m + 1 := Nat.mod_lt x (Nat.succ_pos m)
    have hA_decomp := decomp_A hx
    have hB_decomp := decomp_B_survive hx hmod
    have hy_ge : m + 1 ≤ x - x / (m + 1) := hB_decomp.1
    have hA_eq : m * (x - m) = (x - x / (m + 1) - m) * (m + 1) + (m - x % (m + 1)) := hA_decomp.2
    have hB_eq : m * (x - m - 1) =
        (x - x / (m + 1) - (m + 1)) * (m + 1) + (m + 1 - x % (m + 1)) := hB_decomp.2
    have hA_div : m * (x - m) / (m + 1) = x - x / (m + 1) - m := by
      rw [hA_eq]; exact nat_div_of_mul_add (by omega)
    have hB_div : m * (x - m - 1) / (m + 1) = x - x / (m + 1) - (m + 1) := by
      rw [hB_eq]; exact nat_div_of_mul_add (by omega)
    have hAge : m + 1 ≤ m * (x - m) := by
      have : 1 ≤ x - x / (m + 1) - m := by omega
      have h1 : m + 1 ≤ (x - x / (m + 1) - m) * (m + 1) := Nat.le_mul_of_pos_left (m + 1) this
      omega
    have hA_step : (kurkovStep s).A =
        (((m + 1) * (x - x / (m + 1) - (m + 1)) : Nat) : Int) := by
      simp only [kurkovStep, s]
      rw [kurkovMap_nat (m * (x - m)) (m + 1) (by omega), hA_div]
      have hnotlt : ¬ (m * (x - m) < m + 1) := by omega
      simp only [hnotlt, ↓reduceIte]
      have hsub : x - x / (m + 1) - m - 1 = x - x / (m + 1) - (m + 1) := by omega
      rw [hsub]
    by_cases hy_eq : x - x / (m + 1) = m + 1
    · -- Subcase 2a: `y = m + 1`, so `n` survives forever at rank `k = m + 1`!
      -- Step `m + 1` gives `A = 0, B = m + 1`; step `m + 2` gives `C = -(m + 1), A = B = m + 2`.
      have hcls_y : flaviusClassifyAux (x - x / (m + 1)) (m + 1) = .survivor (m + 1) := by
        unfold flaviusClassifyAux
        simp [hy_eq]
      rw [hcls_y]
      dsimp only
      have hA1 : (kurkovStep s).A = 0 := by
        rw [hA_step, hy_eq]; simp
      have hBlt : m * (x - m - 1) < m + 1 := by
        rw [hB_eq, hy_eq, Nat.sub_self, Nat.zero_mul, Nat.zero_add]; omega
      have hB1 : (kurkovStep s).B = ((m + 1 : Nat) : Int) := by
        simp only [kurkovStep, s]
        rw [kurkovMap_nat (m * (x - m - 1)) (m + 1) (by omega)]
        simp [hBlt]
      have hs1_eq : kurkovStep s =
          { A := ((0 : Nat) : Int), B := ((m + 1 : Nat) : Int), C := (kurkovStep s).C, m := m + 1 } := by
        cases hks : kurkovStep s with
        | mk A' B' C' m' =>
          have hA' : A' = ((0 : Nat) : Int) := by
            have : (kurkovStep s).A = A' := by rw [hks]
            rw [← this]; exact hA1
          have hB' : B' = ((m + 1 : Nat) : Int) := by
            have : (kurkovStep s).B = B' := by rw [hks]
            rw [← this]; exact hB1
          have hm' : m' = m + 1 := by
            have : (kurkovStep s).m = m + 1 := rfl
            rw [← this, hks]
          subst hA'; subst hB'; subst hm'; rfl
      have hne1 : (kurkovStep s).A ≠ (kurkovStep s).B := by
        rw [hA1, hB1]; omega
      have hA2 : (kurkovStep (kurkovStep s)).A = ((m + 2 : Nat) : Int) := by
        rw [hs1_eq]
        simp only [kurkovStep]
        have h0 := kurkovMap_nat 0 (m + 2) (by omega)
        have hlt : 0 < m + 2 := by omega
        simp only [hlt, ↓reduceIte] at h0
        exact h0
      have hB2 : (kurkovStep (kurkovStep s)).B = ((m + 2 : Nat) : Int) := by
        rw [hs1_eq]
        simp only [kurkovStep]
        have h1 := kurkovMap_nat (m + 1) (m + 2) (by omega)
        have hlt : m + 1 < m + 2 := by omega
        simp only [hlt, ↓reduceIte] at h1
        exact h1
      have hC2 : (kurkovStep (kurkovStep s)).C = -((m + 1 : Nat) : Int) := by
        rw [hs1_eq]
        simp only [kurkovStep]
        omega
      have hm2 : (kurkovStep (kurkovStep s)).m = m + 2 := by
        rw [hs1_eq]
        rfl
      have hT : m + 1 + 1 - m = 2 := by omega
      rw [hT]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · exact haltsAt_succ_of_ne hne (haltsAt_succ_of_ne hne1
          ⟨by intro t ht; omega, Eq.trans hA2 hB2.symm⟩)
      · exact hC2
      · exact hm2
    · -- Subcase 2b: `y > m + 1`, invariant holds at `(y, m + 1)`!
      have hy_gt : m + 1 < x - x / (m + 1) := by omega
      have hBge : m + 1 ≤ m * (x - m - 1) := by
        have : 1 ≤ x - x / (m + 1) - (m + 1) := by omega
        have h1 : m + 1 ≤ (x - x / (m + 1) - (m + 1)) * (m + 1) :=
          Nat.le_mul_of_pos_left (m + 1) this
        omega
      have hB_step : (kurkovStep s).B =
          (((m + 1) * (x - x / (m + 1) - (m + 1) - 1) : Nat) : Int) := by
        simp only [kurkovStep, s]
        rw [kurkovMap_nat (m * (x - m - 1)) (m + 1) (by omega), hB_div]
        have hnotlt : ¬ (m * (x - m - 1) < m + 1) := by omega
        simp [hnotlt]
      have hstep_eq : kurkovStep s =
          { A := (((m + 1) * (x - x / (m + 1) - (m + 1)) : Nat) : Int),
            B := (((m + 1) * (x - x / (m + 1) - (m + 1) - 1) : Nat) : Int),
            C := (kurkovStep s).C,
            m := m + 1 } := by
        cases hks : kurkovStep s with
        | mk A' B' C' m' =>
          have hA' : A' = (((m + 1) * (x - x / (m + 1) - (m + 1)) : Nat) : Int) := by
            rw [← hA_step, hks]
          have hB' : B' = (((m + 1) * (x - x / (m + 1) - (m + 1) - 1) : Nat) : Int) := by
            rw [← hB_step, hks]
          have hm' : m' = m + 1 := by
            have : (kurkovStep s).m = m + 1 := rfl
            rw [← this, hks]
          subst hA'; subst hB'; subst hm'; rfl
      have hrec := ih (kurkovStep s).C (by omega) hy_gt
      dsimp only at hrec
      rw [← hstep_eq] at hrec
      cases hcls : flaviusClassifyAux (x - x / (m + 1)) (m + 1) with
      | eliminated r₀ =>
        rw [hcls] at hrec
        dsimp only
        rcases hrec with ⟨hr₀, hhalt, hC, hm'⟩
        have hT : r₀ + 1 - m = (r₀ + 1 - (m + 1)) + 1 := by omega
        rw [hT]
        exact ⟨by omega, haltsAt_succ_of_ne hne hhalt, hC, hm'⟩
      | survivor k =>
        rw [hcls] at hrec
        dsimp only
        rcases hrec with ⟨hk, hhalt, hC, hm'⟩
        have hT : k + 1 - m = (k + 1 - (m + 1)) + 1 := by omega
        rw [hT]
        exact ⟨by omega, haltsAt_succ_of_ne hne hhalt, hC, hm'⟩

/-- **Strong Signed Classification & Exact Stopping Time Theorem** for all `n ≥ 1`:
    - If `n` is eliminated in round `r ≥ 1`, Kurkov's loop halts at exact step `T = r + 1`
      with `C_T = +r` and `m_T = r + 1`.
    - If `n` survives forever as the `k`-th term of A000960 (`k ≥ 1`), Kurkov's loop halts at
      exact step `T = k + 1` with `C_T = -k` and `m_T = k + 1`. -/
theorem kurkov_full_classification (n : Nat) (hn : 1 ≤ n) :
    match flaviusClassify n with
    | .eliminated r =>
      1 ≤ r ∧
        HaltsAt (kurkovInit n) (r + 1) ∧
        (kurkovIter (r + 1) (kurkovInit n)).C = (r : Int) ∧
        (kurkovIter (r + 1) (kurkovInit n)).m = r + 1
    | .survivor k =>
      1 ≤ k ∧
        HaltsAt (kurkovInit n) (k + 1) ∧
        (kurkovIter (k + 1) (kurkovInit n)).C = -(k : Int) ∧
        (kurkovIter (k + 1) (kurkovInit n)).m = k + 1 := by
  have hne0 : (kurkovInit n).A ≠ (kurkovInit n).B := by
    simp only [kurkovInit]; omega
  by_cases hn1 : n = 1
  · subst hn1
    have hcls : flaviusClassify 1 = .survivor 1 := by
      unfold flaviusClassify flaviusClassifyAux
      simp
    rw [hcls]
    have hs1 : kurkovStep (kurkovInit 1) = { A := 0, B := 1, C := 1, m := 1 } := by
      decide
    have hs2 : kurkovStep (kurkovStep (kurkovInit 1)) = { A := 2, B := 2, C := -1, m := 2 } := by
      decide
    refine ⟨Nat.le_refl 1, ?_, ?_, ?_⟩
    · refine haltsAt_succ_of_ne hne0 (haltsAt_succ_of_ne ?_ ⟨by intro t ht; omega, ?_⟩)
      · rw [hs1]; decide
      · simp [kurkovIter, hs2]
    · simp [kurkovIter, hs2]
    · simp [kurkovIter, hs2]
  · have hn2 : 1 < n := by omega
    have hstep1 : kurkovStep (kurkovInit n) =
        { A := ((1 * (n - 1) : Nat) : Int),
          B := ((1 * (n - 1 - 1) : Nat) : Int),
          C := 1,
          m := 1 } := by
      simp only [kurkovStep, kurkovInit, Nat.zero_add, Nat.one_mul]
      have hA : (↑(Int.natAbs ((n : Int) - ((1 : Nat) : Int) - (n : Int) % ((1 : Nat) : Int))) : Int) =
          ((n - 1 : Nat) : Int) := by
        have h := kurkovMap_nat n 1 (Nat.le_refl 1)
        have hnotlt : ¬ (n < 1) := by omega
        simp only [hnotlt, ↓reduceIte, Nat.one_mul, Nat.div_one] at h
        exact h
      have hB_cast : (n : Int) - 1 = ((n - 1 : Nat) : Int) := by omega
      have hB : (↑(Int.natAbs (((n : Int) - 1) - ((1 : Nat) : Int) -
          ((n : Int) - 1) % ((1 : Nat) : Int))) : Int) = ((n - 1 - 1 : Nat) : Int) := by
        rw [hB_cast]
        have h := kurkovMap_nat (n - 1) 1 (Nat.le_refl 1)
        have hnotlt : ¬ (n - 1 < 1) := by omega
        simp only [hnotlt, ↓reduceIte, Nat.one_mul, Nat.div_one] at h
        exact h
      have hC : (n : Int) - ((n : Int) - 1) = 1 := by omega
      rw [hA, hB, hC]
    have hinv := kurkov_invariant n 1 1 (Nat.le_refl 1) hn2
    dsimp only at hinv
    rw [← hstep1] at hinv
    unfold flaviusClassify
    cases hcls : flaviusClassifyAux n 1 with
    | eliminated r =>
      rw [hcls] at hinv
      rcases hinv with ⟨hr, hhalt, hC, hm'⟩
      have hT : r + 1 - 1 = r := by omega
      rw [hT] at hhalt hC hm'
      refine ⟨hr, haltsAt_succ_of_ne hne0 hhalt, ?_, ?_⟩
      · simpa [kurkovIter] using hC
      · simpa [kurkovIter] using hm'
    | survivor k =>
      rw [hcls] at hinv
      rcases hinv with ⟨hk, hhalt, hC, hm'⟩
      have hT : k + 1 - 1 = k := by omega
      rw [hT] at hhalt hC hm'
      refine ⟨by omega, haltsAt_succ_of_ne hne0 hhalt, ?_, ?_⟩
      · simpa [kurkovIter] using hC
      · simpa [kurkovIter] using hm'

/-- **Main Theorem (Mikhail Kurkov's Conjecture for OEIS A278528, May 19, 2025):**
    For every integer `n ≥ 1`, Kurkov's iterative algorithm terminates at a unique step `T ≥ 2`,
    and its final state `s_T = kurkovIter T (kurkovInit n)` satisfies:
    1. `[s_T.C > 0] * s_T.C = flaviusRound n` (OEIS A278528),
    2. `s_T.C = flaviusSigned n` (`+r` for elimination round `r`, `-k` for `k`-th survivor of A000960),
    3. `T = s_T.C.natAbs + 1` (exact iteration count). -/
theorem kurkov_conjecture_A278528 (n : Nat) (hn : 1 ≤ n) :
    ∃ T : Nat,
      HaltsAt (kurkovInit n) T ∧
      kurkovOutput (kurkovIter T (kurkovInit n)).C = (flaviusRound n : Int) ∧
      (kurkovIter T (kurkovInit n)).C = flaviusSigned n ∧
      T = (kurkovIter T (kurkovInit n)).C.natAbs + 1 := by
  have h := kurkov_full_classification n hn
  unfold flaviusRound flaviusSigned
  cases hcls : flaviusClassify n with
  | eliminated r =>
    rw [hcls] at h
    dsimp only
    rcases h with ⟨hr, hhalt, hC, _⟩
    refine ⟨r + 1, hhalt, ?_, hC, ?_⟩
    · rw [hC]; unfold kurkovOutput; split <;> omega
    · rw [hC]; simp
  | survivor k =>
    rw [hcls] at h
    dsimp only
    rcases h with ⟨hk, hhalt, hC, _⟩
    refine ⟨k + 1, hhalt, ?_, hC, ?_⟩
    · rw [hC]; unfold kurkovOutput; split <;> omega
    · rw [hC]; simp

/-- **End-to-End Theorem directly against the literal list-filtering Flavius sieve**:
    For every `n ≥ 1` and every `N ≥ n`, Kurkov's algorithm terminates at a unique step `T`
    with final state `s_T = kurkovIter T (kurkovInit n)`, and:
    - If `s_T.C > 0`, letting `r := s_T.C.toNat`, we have `r ≥ 1`, `n ∈ flaviusList N j` for all
      `j < r`, and `n ∉ flaviusList N j` for all `j ≥ r` (so `n` is eliminated in round `r`).
    - If `s_T.C ≤ 0`, then `n ∈ flaviusList N j` for ALL `j` (so `n` is never removed), and
      moreover letting `k := (-s_T.C).toNat`, we have `k ≥ 1` and
      `(flaviusList N j)[k - 1]? = some n` for all `j ≥ k - 1` (so `n = A000960(k)`). -/
theorem kurkov_vs_literal_flavius_sieve (n N : Nat) (hn : 1 ≤ n) (hle : n ≤ N) :
    ∃ T : Nat,
      HaltsAt (kurkovInit n) T ∧
      let C := (kurkovIter T (kurkovInit n)).C
      (C > 0 →
        let r := C.toNat
        1 ≤ r ∧ (∀ j, j < r → n ∈ flaviusList N j) ∧ (∀ j, r ≤ j → n ∉ flaviusList N j)) ∧
      (C ≤ 0 →
        let k := (-C).toNat
        1 ≤ k ∧ (∀ j, n ∈ flaviusList N j) ∧
          (∀ j, k - 1 ≤ j → (flaviusList N j)[k - 1]? = some n)) := by
  have hk := kurkov_full_classification n hn
  have hf := flaviusClassify_spec hn hle
  cases hcls : flaviusClassify n with
  | eliminated r =>
    rw [hcls] at hk hf
    rcases hk with ⟨hr, hhalt, hC, _⟩
    refine ⟨r + 1, hhalt, ?_, ?_⟩
    · intro _
      have hto : (kurkovIter (r + 1) (kurkovInit n)).C.toNat = r := by rw [hC]; omega
      simpa only [hto] using hf
    · intro hle0
      rw [hC] at hle0
      omega
  | survivor k =>
    rw [hcls] at hk hf
    rcases hk with ⟨hk1, hhalt, hC, _⟩
    refine ⟨k + 1, hhalt, ?_, ?_⟩
    · intro hgt0
      rw [hC] at hgt0
      omega
    · intro _
      have hto : (-(kurkovIter (k + 1) (kurkovInit n)).C).toNat = k := by rw [hC]; omega
      simpa only [hto] using hf

/-! ## Section 6: Kernel-Verified Sanity Checks on OEIS A278528 & A000960 -/

example : flaviusList 20 5 = [1, 3, 7, 13, 19] := by decide

example : (kurkovIter 2 (kurkovInit 1)).C = -1 ∧ (kurkovIter 2 (kurkovInit 1)).A = (kurkovIter 2 (kurkovInit 1)).B := by decide
example : (kurkovIter 5 (kurkovInit 13)).C = -4 ∧ (kurkovIter 5 (kurkovInit 13)).A = (kurkovIter 5 (kurkovInit 13)).B := by decide
example : (kurkovIter 5 (kurkovInit 15)).C = 4 ∧ (kurkovIter 5 (kurkovInit 15)).A = (kurkovIter 5 (kurkovInit 15)).B := by decide

example : flaviusRound 1 = 0 ∧ flaviusRound 2 = 1 ∧ flaviusRound 3 = 0 ∧
    flaviusRound 5 = 2 ∧ flaviusRound 9 = 3 ∧ flaviusRound 13 = 0 ∧ flaviusRound 15 = 4 := by
  simp [flaviusRound, flaviusClassify, flaviusClassifyAux]

end OEISA278528

#print axioms OEISA278528.kurkov_conjecture_A278528
#print axioms OEISA278528.kurkov_vs_literal_flavius_sieve
#print axioms OEISA278528.kurkovIter_nonneg

