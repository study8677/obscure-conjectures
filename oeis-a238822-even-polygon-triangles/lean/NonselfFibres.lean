import ShortFibreStable

namespace A238822Even.ResidueLift
open Lean.Grind A401089 RootCharacterSum PolynomialFrobenius TreeReduction
attribute [local instance] Ring.intCast Semiring.natCast
variable {A : Type} [CommRing A]

def conjugateLabel (q t : Nat) : Nat := (q-t)%q

theorem label_lt {q : Nat} (hq : 0<q) (t : Nat) : conjugateLabel q t<q :=
  Nat.mod_lt _ hq

theorem label_involutive {q t : Nat} (_hq : 0<q) (ht : t<q) :
    conjugateLabel q (conjugateLabel q t)=t := by
  by_cases ht0 : t=0
  · subst t
    simp [conjugateLabel]
  · have h0 : q-t<q := by omega
    have h1 : q-(q-t)=t := by omega
    unfold conjugateLabel
    rw [Nat.mod_eq_of_lt h0,h1,Nat.mod_eq_of_lt ht]

theorem label_reflect {q m r : Nat} (hq : 0<q) (hr : r<q*m) :
    (q*m-r)%q=conjugateLabel q (r%q) := by
  by_cases h : r%q=0
  · rw [(conjugate_zero_residue hq hr h).1,h]
    simp [conjugateLabel]
  · rw [(conjugate_nonzero_residue hq hr h).1,conjugateLabel]
    have hrpos : 0<r%q := by omega
    have hrmod := Nat.mod_lt r hq
    exact (Nat.mod_eq_of_lt (by omega)).symm

def signed (N a b c : Nat) : List Nat := [a,N-a,b,N-b,c,N-c]

theorem length_normalized_count (q t : Nat) (xs : List Nat) :
    (normalizedTerms q t xs).length=(xs.map (·%q)).count t := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x%q=t <;> simp [normalizedTerms,h,ih] <;> omega

private theorem paired_label_count {q u t : Nat} (hq : 0<q) (uB : u<q) (tB : t<q) :
    ([u,conjugateLabel q u] : List Nat).count t =
      ([u,conjugateLabel q u] : List Nat).count (conjugateLabel q t) := by
  have e : conjugateLabel q u=t ↔ u=conjugateLabel q t := by
    constructor
    · intro h
      have e' := congrArg (conjugateLabel q) h
      rwa [label_involutive hq uB] at e'
    · intro h
      rw [h,label_involutive hq tB]
  have e' : conjugateLabel q u=conjugateLabel q t ↔ u=t := by
    constructor
    · intro h
      have hh := congrArg (conjugateLabel q) h
      rwa [label_involutive hq uB,label_involutive hq tB] at hh
    · intro h
      rw [h]
  simp only [List.count_cons,List.count_nil,beq_iff_eq,e,e',Nat.zero_add,Nat.add_comm]

theorem conjugate_fibre_length {q m a b c t : Nat}
    (hq : 0<q) (aB : a<q*m) (bB : b<q*m) (cB : c<q*m) (tB : t<q) :
    (normalizedTerms q t (signed (q*m) a b c)).length =
      (normalizedTerms q (conjugateLabel q t) (signed (q*m) a b c)).length := by
  rw [length_normalized_count,length_normalized_count]
  have hS : signed (q*m) a b c=[a,q*m-a]++[b,q*m-b]++[c,q*m-c] := rfl
  rw [hS]
  simp only [List.map_append,List.count_append,List.map_cons,List.map_nil,
    label_reflect hq aB,label_reflect hq bB,label_reflect hq cB]
  rw [paired_label_count hq (Nat.mod_lt _ hq) tB,paired_label_count hq (Nat.mod_lt _ hq) tB,
    paired_label_count hq (Nat.mod_lt _ hq) tB]

private theorem count_two_le (a b : Nat) (h : a≠b) (xs : List Nat) :
    xs.count a+xs.count b≤xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons,List.length_cons,beq_iff_eq]
    split <;> split <;> omega

private theorem count_three_le (a b c : Nat) (h1 : a≠b) (h2 : a≠c) (h3 : b≠c)
    (xs : List Nat) : xs.count a+xs.count b+xs.count c≤xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons,List.length_cons,beq_iff_eq]
    split <;> split <;> split <;> omega

theorem two_fibre_bound (q t u : Nat) (h : t≠u) (xs : List Nat) :
    (normalizedTerms q t xs).length+(normalizedTerms q u xs).length≤xs.length := by
  simpa [length_normalized_count] using count_two_le t u h (xs.map (·%q))

theorem three_fibre_bound (q t u v : Nat) (h1 : t≠u) (h2 : t≠v) (h3 : u≠v)
    (xs : List Nat) :
    (normalizedTerms q t xs).length+(normalizedTerms q u xs).length+
      (normalizedTerms q v xs).length≤xs.length := by
  simpa [length_normalized_count] using count_three_le t u v h1 h2 h3 (xs.map (·%q))

private theorem list_two {xs : List Nat} (h : xs.length=2) : ∃ a b, xs=[a,b] := by
  cases xs with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp at h
    | cons b t =>
      cases t with
      | nil => exact ⟨a,b,rfl⟩
      | cons c t => simp at h

private theorem list_three {xs : List Nat} (h : xs.length=3) :
    ∃ a b c, xs=[a,b,c] := by
  cases xs with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp at h
    | cons b t =>
      cases t with
      | nil => simp at h
      | cons c t =>
        cases t with
        | nil => exact ⟨a,b,c,rfl⟩
        | cons e t => simp at h

theorem signed_exponents_bound {N a b c : Nat}
    (a0 : 0<a) (aN : a<N) (b0 : 0<b) (bN : b<N) (c0 : 0<c) (cN : c<N) :
    ∀ j∈signed N a b c, j<N := by
  intro j h
  simp only [signed,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

/-- All nonempty fibres are pairs, or all are triples, if a non-self-conjugate
residue occurs. This does not assume a preferred ordering of the three radii. -/
theorem nonself_stable {q d a b c : Nat} (hq : 0<q) (hd : d=1∨d=5)
    (a0 : 0<a) (aN : a<q*(6*d)) (b0 : 0<b) (bN : b<q*(6*d))
    (c0 : 0<c) (cN : c<q*(6*d))
    (x : A) (hx : IsExactRoot x (6*d))
    (hInt : ∀ z : Int, z≠0 → (z:A)≠0)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (hz : ∀ t, t<q →
      sumR (normalizedTerms q t (signed (q*(6*d)) a b c)) (fun j => x^j)=0)
    (hex : ∃ t, t<q ∧ conjugateLabel q t≠t ∧
      0<(normalizedTerms q t (signed (q*(6*d)) a b c)).length) :
    Stable (q*(6*d)) (q*((6*d)/2)) (signed (q*(6*d)) a b c) ∨
    Stable (q*(6*d)) (q*((6*d)/3)) (signed (q*(6*d)) a b c) := by
  let m := 6*d
  let xs := signed (q*m) a b c
  let F (t : Nat) := normalizedTerms q t xs
  have m0 : 0<m := by dsimp [m]; omega
  have len : xs.length=6 := rfl
  have bound (t : Nat) (j : Nat) (hj : j∈F t) : j<m :=
    normalizedTerms_bounded q m t hq xs (signed_exponents_bound a0 aN b0 bN c0 cN) _ hj
  have not1 (t : Nat) (ht : t<q) : (F t).length≠1 := by
    intro e
    obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp e
    have jb : j<m := bound t j (hj ▸ List.mem_cons_self)
    have he : sumR [j] (fun k => x^k)=0 := hj ▸ hz t ht
    exact no_single_root x hx.1
      (by simpa [Ring.intCast_one] using hInt 1 (by decide)) jb he
  have mirror (t : Nat) (ht : t<q) :
      (F t).length=(F (conjugateLabel q t)).length := conjugate_fibre_length hq aN bN cN ht
  by_cases three : ∃ t, t<q ∧ conjugateLabel q t≠t ∧ (F t).length=3
  · rcases three with ⟨t,ht,hne,h3⟩
    let u := conjugateLabel q t
    have hu : u<q := label_lt hq t
    have u3 : (F u).length=3 := (mirror t ht).symm.trans h3
    right
    apply lift_stability hq m0
    intro v hv
    change Stable m (m/3) (F v)
    by_cases vt : v=t
    · subst v
      obtain ⟨i,j,k,e⟩ := list_three h3
      have iB := bound t i (e ▸ List.mem_cons_self)
      have jB := bound t j (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have kB := bound t k (e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [e]
      exact stable_triple_from_table d i j k hd iB jB kB x hx hInt dom (e ▸ hz t ht)
    · by_cases vu : v=u
      · subst v
        obtain ⟨i,j,k,e⟩ := list_three u3
        have iB := bound u i (e ▸ List.mem_cons_self)
        have jB := bound u j (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have kB := bound u k (e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        rw [e]
        exact stable_triple_from_table d i j k hd iB jB kB x hx hInt dom (e ▸ hz u hu)
      · have le : (F t).length+(F u).length+(F v).length≤xs.length :=
          three_fibre_bound q t u v (Ne.symm hne) (Ne.symm vt) (Ne.symm vu) xs
        have e : (F v).length=0 := by omega
        rw [List.length_eq_zero_iff.mp e]
        exact empty_stable _ _
  · rcases hex with ⟨t,ht,hne,tpos⟩
    change 0<(F t).length at tpos
    let u := conjugateLabel q t
    have hu : u<q := label_lt hq t
    have equ : (F t).length=(F u).length := mirror t ht
    have le : (F t).length+(F u).length≤xs.length :=
      two_fibre_bound q t u (Ne.symm hne) xs
    have h3 : (F t).length≠3 := fun h=>three ⟨t,ht,hne,h⟩
    have h1 := not1 t ht
    have t2 : (F t).length=2 := by omega
    have u2 : (F u).length=2 := equ.symm.trans t2
    left
    apply lift_stability hq m0
    intro v hv
    change Stable m (m/2) (F v)
    have vB : (F v).length≤2 := by
      by_cases vt : v=t
      · rw [vt,t2]; exact Nat.le_refl _
      by_cases vu : v=u
      · rw [vu,u2]; exact Nat.le_refl _
      have L : (F t).length+(F u).length+(F v).length≤xs.length :=
        three_fibre_bound q t u v (Ne.symm hne) (Ne.symm vt) (Ne.symm vu) xs
      omega
    have v1 := not1 v hv
    rcases (show (F v).length=0∨(F v).length=2 by omega) with zero|two
    · rw [List.length_eq_zero_iff.mp zero]
      exact empty_stable _ _
    · obtain ⟨i,j,e⟩ := list_two two
      have iB := bound v i (e ▸ List.mem_cons_self)
      have jB := bound v j (e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      rw [e]
      exact stable_pair_from_table d i j hd iB jB x hx hInt dom (e ▸ hz v hv)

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
