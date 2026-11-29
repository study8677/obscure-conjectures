import A400778.CommRing

/-!
# Finite Lists, Counting Bijections, and Sign-Reversing Involutions

Clean finite-set counting and summation utilities over `List α` with `Nodup`
in pure Lean 4 (no Mathlib).
-/

namespace A400778

/-- Sum of a list of elements in a `CRing`. -/
def listSum {R : Type} [CRing R] : List R → R
  | [] => CRing.zero
  | x :: xs => CRing.add x (listSum xs)

section ListSum

variable {R : Type} [CRing R]

@[simp] theorem listSum_nil : listSum ([] : List R) = CRing.zero := rfl
@[simp] theorem listSum_cons (x : R) (xs : List R) :
    listSum (x :: xs) = CRing.add x (listSum xs) := rfl

theorem listSum_append (l1 l2 : List R) :
    listSum (l1 ++ l2) = CRing.add (listSum l1) (listSum l2) := by
  induction l1 with
  | nil => simp [CRing.zero_add]
  | cons x xs ih => simp [ih, CRing.add_assoc]

theorem listSum_map_zero {α : Type} (l : List α) :
    listSum (l.map (fun _ => (CRing.zero : R))) = CRing.zero := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [ih, CRing.zero_add]

theorem listSum_map_congr {α : Type} {l : List α} {f g : α → R}
    (h : ∀ x ∈ l, f x = g x) :
    listSum (l.map f) = listSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem listSum_map_add {α : Type} (l : List α) (f g : α → R) :
    listSum (l.map (fun x => CRing.add (f x) (g x))) =
    CRing.add (listSum (l.map f)) (listSum (l.map g)) := by
  induction l with
  | nil => simp [CRing.zero_add]
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, ih]
    rw [CRing.add_assoc, ← CRing.add_assoc (g x), CRing.add_comm (g x) (listSum (xs.map f)),
        CRing.add_assoc (listSum (xs.map f)), ← CRing.add_assoc]

theorem listSum_map_neg {α : Type} (l : List α) (f : α → R) :
    listSum (l.map (fun x => CRing.neg (f x))) = CRing.neg (listSum (l.map f)) := by
  induction l with
  | nil => simp [CRing.neg_zero]
  | cons x xs ih => simp [ih, CRing.neg_add]

theorem listSum_map_mul_left {α : Type} (c : R) (l : List α) (f : α → R) :
    CRing.mul c (listSum (l.map f)) = listSum (l.map (fun x => CRing.mul c (f x))) := by
  induction l with
  | nil => simp [CRing.mul_zero]
  | cons x xs ih => simp [CRing.left_distrib, ih]

theorem listSum_map_mul_right {α : Type} (l : List α) (f : α → R) (c : R) :
    CRing.mul (listSum (l.map f)) c = listSum (l.map (fun x => CRing.mul (f x) c)) := by
  rw [CRing.mul_comm, listSum_map_mul_left]
  exact listSum_map_congr (fun x _ => CRing.mul_comm c (f x))

theorem listSum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → R) :
    listSum ((l.flatMap g).map f) = listSum (l.map (fun a => listSum ((g a).map f))) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, listSum_append, List.map_cons, listSum_cons, ih]

theorem listSum_hom {S : Type} [CRing S] (φ : RingHom R S) (l : List R) :
    φ.toFun (listSum l) = listSum (l.map φ.toFun) := by
  induction l with
  | nil => exact φ.map_zero
  | cons x xs ih => simp [φ.map_add, ih]

theorem not_mem_erase_of_nodup {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup) (a : α) :
    a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hc := List.nodup_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa; simp [List.erase_cons_head, hc.1]
    · have hne : (x == a) = false := beq_false_of_ne hxa
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨Ne.symm hxa, ih hc.2⟩

theorem nodup_map_inj {α β : Type} {l : List α} (hnd : l.Nodup) {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hc := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hc.2⟩
    rintro ⟨y, hy, hfy⟩
    exact hc.1 (hinj y x hfy ▸ hy)

theorem filter_erase_of_false {α : Type} [DecidableEq α] (l : List α) (p : α → Bool)
    (a : α) (hpa : p a = false) :
    (l.erase a).filter p = l.filter p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase_cons_head, hpa]
    · have hne : (x == a) = false := beq_false_of_ne hxa
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.filter_cons, ih]

/-- Extracting an element `a ∈ l` via `List.erase` (for `DecidableEq α`). -/
theorem listSum_map_erase {α : Type} [DecidableEq α] {l : List α} {a : α}
    (ha : a ∈ l) (f : α → R) :
    listSum (l.map f) = CRing.add (f a) (listSum ((l.erase a).map f)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      simp [List.erase_cons_head]
    · have hne : (x == a) = false := beq_false_of_ne hxa
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, List.map_cons, listSum_cons]
      have hmem : a ∈ xs := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact False.elim (hxa rfl)
        · exact hmem
      rw [ih hmem, ← CRing.add_assoc, CRing.add_comm (f x) (f a), CRing.add_assoc]

theorem listSum_map_single {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) (f : α → R) (hzero : ∀ x ∈ l, x ≠ a → f x = CRing.zero) :
    listSum (l.map f) = f a := by
  rw [listSum_map_erase ha f]
  have hrest : listSum ((l.erase a).map f) = CRing.zero := by
    rw [← listSum_map_zero (l.erase a)]
    apply listSum_map_congr
    intro x hx
    have hmem : x ∈ l := List.mem_of_mem_erase hx
    have hne : x ≠ a := fun heq => by
      subst heq
      exact not_mem_erase_of_nodup hnd x hx
    exact hzero x hmem hne
  rw [hrest, CRing.add_zero]

/-- Reindexing `listSum` by a bijection between two `Nodup` lists. -/
theorem listSum_eq_of_bij {α β : Type} [DecidableEq α] [DecidableEq β]
    {la : List α} {lb : List β} (hnda : la.Nodup) (hndb : lb.Nodup)
    (e : α → β) (eInv : β → α)
    (hmem_e : ∀ a ∈ la, e a ∈ lb)
    (hmem_inv : ∀ b ∈ lb, eInv b ∈ la)
    (hl : ∀ a ∈ la, eInv (e a) = a)
    (hr : ∀ b ∈ lb, e (eInv b) = b)
    (f : α → R) (g : β → R) (hfg : ∀ a ∈ la, f a = g (e a)) :
    listSum (la.map f) = listSum (lb.map g) := by
  induction la generalizing lb with
  | nil =>
    cases lb with
    | nil => rfl
    | cons b bs =>
      have := hmem_inv b (by simp)
      cases this
  | cons a as ih =>
    have hnda_cons := List.nodup_cons.mp hnda
    have ha_not_as : a ∉ as := hnda_cons.1
    have hnd_as : as.Nodup := hnda_cons.2
    have hea : e a ∈ lb := hmem_e a (by simp)
    rw [List.map_cons, listSum_cons, listSum_map_erase hea g, hfg a (by simp)]
    congr 1
    apply ih hnd_as (hndb.erase (e a))
    · intro x hx
      have hx_mem : x ∈ a :: as := by simp [hx]
      have hex : e x ∈ lb := hmem_e x hx_mem
      have hne : e x ≠ e a := by
        intro heq
        have := congrArg eInv heq
        rw [hl x hx_mem, hl a (by simp)] at this
        exact ha_not_as (this ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr hex
    · intro y hy
      have hy_lb : y ∈ lb := List.mem_of_mem_erase hy
      have hy_ne : y ≠ e a := fun heq => not_mem_erase_of_nodup hndb (e a) (heq ▸ hy)
      have hinv_mem : eInv y ∈ a :: as := hmem_inv y hy_lb
      rcases List.mem_cons.mp hinv_mem with heq | hmem
      · exfalso
        have := hr y hy_lb
        rw [heq] at this
        exact hy_ne this.symm
      · exact hmem
    · intro x hx; exact hl x (by simp [hx])
    · intro y hy; exact hr y (List.mem_of_mem_erase hy)
    · intro x hx; exact hfg x (by simp [hx])

/-- Length equality from a bijection between two `Nodup` lists. -/
theorem length_eq_of_bij {α β : Type} [DecidableEq α] [DecidableEq β]
    {la : List α} {lb : List β} (hnda : la.Nodup) (hndb : lb.Nodup)
    (e : α → β) (eInv : β → α)
    (hmem_e : ∀ a ∈ la, e a ∈ lb)
    (hmem_inv : ∀ b ∈ lb, eInv b ∈ la)
    (hl : ∀ a ∈ la, eInv (e a) = a)
    (hr : ∀ b ∈ lb, e (eInv b) = b) :
    la.length = lb.length := by
  have hsum := listSum_eq_of_bij (R := Int) hnda hndb e eInv hmem_e hmem_inv hl hr
    (fun _ => (1 : Int)) (fun _ => (1 : Int)) (fun _ _ => rfl)
  have hlen : ∀ {γ : Type} (l : List γ),
      listSum (R := Int) (l.map (fun _ => (1 : Int))) = (l.length : Int) := by
    intro γ l
    induction l with
    | nil => rfl
    | cons _ xs ih =>
      show (1 : Int) + listSum (R := Int) (xs.map (fun _ => (1 : Int))) = ((xs.length + 1 : Nat) : Int)
      rw [ih]; omega
  rw [hlen, hlen] at hsum
  omega

/-- Sign-reversing involution cancellation on a `Nodup` list:
    if `ι` is an involution on `l` such that `ι x ≠ x` implies `f (ι x) = - f x`,
    then `listSum (l.map f) = listSum ((l.filter (fun x => decide (ι x = x))).map f)`. -/
theorem listSum_involution {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (ι : α → α) (hmem : ∀ x ∈ l, ι x ∈ l) (hinv : ∀ x ∈ l, ι (ι x) = x)
    (f : α → R) (hneg : ∀ x ∈ l, ι x ≠ x → f (ι x) = CRing.neg (f x)) :
    listSum (l.map f) = listSum ((l.filter (fun x => decide (ι x = x))).map f) := by
  -- Strong induction on `l.length`
  suffices ∀ n (l : List α), l.length ≤ n → l.Nodup →
      (∀ x ∈ l, ι x ∈ l) → (∀ x ∈ l, ι (ι x) = x) →
      (∀ x ∈ l, ι x ≠ x → f (ι x) = CRing.neg (f x)) →
      listSum (l.map f) = listSum ((l.filter (fun x => decide (ι x = x))).map f) by
    exact this l.length l (Nat.le_refl _) hnd hmem hinv hneg
  intro n
  induction n with
  | zero =>
    intro l hlen _ _ _ _
    cases l with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro l hlen hnd hmem hinv hneg
    cases l with
    | nil => rfl
    | cons x xs =>
      have hnd_cons := List.nodup_cons.mp hnd
      have hx_not_xs : x ∉ xs := hnd_cons.1
      have hnd_xs : xs.Nodup := hnd_cons.2
      by_cases hfix : ι x = x
      · -- Fixed point: keep `x` and recurse on `xs`
        simp only [List.map_cons, listSum_cons, List.filter_cons, hfix, decide_true]
        congr 1
        apply ih xs (by simp at hlen; omega) hnd_xs
        · intro y hy
          have hiy := hmem y (by simp [hy])
          rcases List.mem_cons.mp hiy with heq | hmem'
          · exfalso
            have := hinv y (by simp [hy])
            rw [heq, hfix] at this
            exact hx_not_xs (this ▸ hy)
          · exact hmem'
        · intro y hy; exact hinv y (by simp [hy])
        · intro y hy hne; exact hneg y (by simp [hy]) hne
      · -- Non-fixed pair `{x, ι x}` cancels!
        have hix_mem : ι x ∈ xs := by
          rcases List.mem_cons.mp (hmem x (by simp)) with heq | hmem'
          · exact False.elim (hfix heq)
          · exact hmem'
        let rest := xs.erase (ι x)
        have hrest_len : rest.length ≤ k := by
          have h1 : rest.length = xs.length - 1 := List.length_erase_of_mem hix_mem
          have hpos : 0 < xs.length := List.length_pos_of_mem hix_mem
          simp only [List.length_cons] at hlen
          omega
        have hrest_nd : rest.Nodup := hnd_xs.erase (ι x)
        have hrest_mem : ∀ y ∈ rest, ι y ∈ rest := by
          intro y hy
          have hy_xs : y ∈ xs := List.mem_of_mem_erase hy
          have hy_ne_ix : y ≠ ι x := fun heq => by subst heq; exact not_mem_erase_of_nodup hnd_xs (ι x) hy
          have hy_ne_x : y ≠ x := fun heq => hx_not_xs (heq ▸ hy_xs)
          have hiy_l : ι y ∈ x :: xs := hmem y (by simp [hy_xs])
          have hiy_xs : ι y ∈ xs := by
            rcases List.mem_cons.mp hiy_l with heq | hmem'
            · exfalso
              have := hinv y (by simp [hy_xs])
              rw [heq] at this
              exact hy_ne_ix this.symm
            · exact hmem'
          have hiy_ne_ix : ι y ≠ ι x := by
            intro heq
            have := congrArg ι heq
            rw [hinv y (by simp [hy_xs]), hinv x (by simp)] at this
            exact hy_ne_x this
          exact (List.mem_erase_of_ne hiy_ne_ix).mpr hiy_xs
        have hrest_inv : ∀ y ∈ rest, ι (ι y) = y :=
          fun y hy => hinv y (by simp [List.mem_of_mem_erase hy])
        have hrest_neg : ∀ y ∈ rest, ι y ≠ y → f (ι y) = CRing.neg (f y) :=
          fun y hy hne => hneg y (by simp [List.mem_of_mem_erase hy]) hne
        -- Left side: `f x + (f (ι x) + sum rest) = sum rest`
        have hlhs : listSum ((x :: xs).map f) = listSum (rest.map f) := by
          rw [List.map_cons, listSum_cons, listSum_map_erase hix_mem f,
              hneg x (by simp) hfix, ← CRing.add_assoc, CRing.add_neg_cancel, CRing.zero_add]
        -- Right side: neither `x` nor `ι x` passes `filter`
        have hix_not_fix : ι (ι x) ≠ ι x := by
          rw [hinv x (by simp)]
          exact Ne.symm hfix
        have hfilter_eq : (x :: xs).filter (fun y => decide (ι y = y)) =
                          rest.filter (fun y => decide (ι y = y)) := by
          simp only [List.filter_cons, hfix, decide_false]
          exact (filter_erase_of_false xs (fun y => decide (ι y = y)) (ι x)
            (decide_eq_false hix_not_fix)).symm
        rw [hlhs, hfilter_eq]
        exact ih rest hrest_len hrest_nd hrest_mem hrest_inv hrest_neg

/-- Filter of a `Nodup` list is `Nodup`. -/
theorem nodup_filter {α : Type} {l : List α} (hnd : l.Nodup) (p : α → Bool) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hc := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    split
    · rw [List.nodup_cons]
      refine ⟨fun hm => hc.1 (List.mem_filter.mp hm).1, ih hc.2⟩
    · exact ih hc.2

/-- Canonical list `[0, 1, ..., n-1]` of all elements of `Fin n`. -/
def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (finList n).map Fin.castSucc ++ [Fin.last n]

theorem mem_finList {n : Nat} (i : Fin n) : i ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [finList, List.mem_append, List.mem_map, List.mem_singleton]
    by_cases h : i = Fin.last k
    · exact Or.inr h
    · left
      have hlt : i.val < k := by
        have := i.isLt; have hne : i.val ≠ k := fun hv => h (Fin.ext hv); omega
      exact ⟨⟨i.val, hlt⟩, ih _, Fin.ext rfl⟩

theorem nodup_finList (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => simp [finList]
  | succ k ih =>
    simp only [finList]
    rw [List.nodup_append]
    refine ⟨?_, by simp, ?_⟩
    · exact nodup_map_inj ih (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
    · intro a ha b hb
      simp only [List.mem_map, List.mem_singleton] at ha hb
      rcases ha with ⟨x, _, rfl⟩
      subst hb
      intro heq
      have := congrArg Fin.val heq
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega

theorem length_finList (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [finList, ih]

theorem listSum_finList {n : Nat} (f : Fin n → R) :
    listSum ((finList n).map f) = finSum f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finList, List.map_append, List.map_map, List.map_singleton,
               listSum_append, listSum_cons, listSum_nil, CRing.add_zero]
    change CRing.add (listSum ((finList k).map (fun i => f i.castSucc))) (f (Fin.last k)) = _
    rw [ih]
    rfl

/-- Cartesian product of two lists. -/
def prodList {α β : Type} (la : List α) (lb : List β) : List (α × β) :=
  la.flatMap (fun a => lb.map (fun b => (a, b)))

theorem mem_prodList {α β : Type} {la : List α} {lb : List β} {a : α} {b : β} :
    (a, b) ∈ prodList la lb ↔ a ∈ la ∧ b ∈ lb := by
  simp [prodList]

theorem length_prodList {α β : Type} (la : List α) (lb : List β) :
    (prodList la lb).length = la.length * lb.length := by
  induction la with
  | nil => simp [prodList]
  | cons x xs ih =>
    simp only [prodList, List.flatMap_cons, List.length_append, List.length_map]
    change lb.length + (prodList xs lb).length = (xs.length + 1) * lb.length
    rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem nodup_prodList {α β : Type} {la : List α} {lb : List β}
    (hnda : la.Nodup) (hndb : lb.Nodup) : (prodList la lb).Nodup := by
  induction la with
  | nil => simp [prodList]
  | cons x xs ih =>
    have hc := List.nodup_cons.mp hnda
    simp only [prodList, List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨nodup_map_inj hndb (fun _ _ h => (Prod.mk.inj h).2), ih hc.2, ?_⟩
    intro p hp q hq heq
    subst heq
    simp only [List.mem_map] at hp
    rcases hp with ⟨b, _, rfl⟩
    have := (mem_prodList.mp hq).1
    exact hc.1 this

/-- All functions `Fin n → Fin m` as a `Nodup` list of length `m ^ n`. -/
def allFuns (n m : Nat) : List (Fin n → Fin m) :=
  match n with
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 =>
    (prodList (allFuns k m) (finList m)).map (fun ⟨f, v⟩ =>
      fun i : Fin (k + 1) =>
        if h : i.val < k then f ⟨i.val, h⟩ else v)

theorem mem_allFuns {n m : Nat} (f : Fin n → Fin m) : f ∈ allFuns n m := by
  induction n with
  | zero =>
    simp only [allFuns, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [allFuns, List.mem_map]
    refine ⟨(fun i : Fin k => f i.castSucc, f (Fin.last k)),
            mem_prodList.mpr ⟨ih _, mem_finList _⟩, ?_⟩
    funext i
    by_cases h : i.val < k
    · simp only [h, ↓reduceDIte]; rfl
    · simp only [h, ↓reduceDIte]
      have hlast : i = Fin.last k := Fin.ext (by
        have := i.isLt; simp only [Fin.val_last]; omega)
      rw [hlast]

theorem nodup_allFuns (n m : Nat) : (allFuns n m).Nodup := by
  induction n with
  | zero => simp [allFuns]
  | succ k ih =>
    simp only [allFuns]
    apply nodup_map_inj (nodup_prodList ih (nodup_finList m))
    intro ⟨f1, v1⟩ ⟨f2, v2⟩ heq
    have hf : f1 = f2 := by
      funext i
      have h := congrFun heq i.castSucc
      simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte] at h
      exact h
    have hv : v1 = v2 := by
      have h := congrFun heq (Fin.last k)
      have hnot : ¬ ((Fin.last k).val < k) := by simp
      simp only [hnot, ↓reduceDIte] at h
      exact h
    subst hf; subst hv; rfl

theorem length_allFuns (n m : Nat) : (allFuns n m).length = m ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [allFuns, List.length_map, length_prodList, ih, length_finList, Nat.pow_succ]

instance instDecidableEqFinFun {n : Nat} {α : Type} [DecidableEq α] : DecidableEq (Fin n → α) :=
  fun f g =>
    if h : (finList n).all (fun i => decide (f i = g i)) then
      isTrue (by
        funext i
        have := (List.all_eq_true.mp h) i (mem_finList i)
        exact of_decide_eq_true this)
    else
      isFalse (by
        intro heq
        apply h
        rw [List.all_eq_true]
        intro i _
        exact decide_eq_true (congrFun heq i))

end ListSum

end A400778
