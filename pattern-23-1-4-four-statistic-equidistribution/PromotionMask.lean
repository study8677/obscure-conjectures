import Std

namespace PoweredCatalan.PromotionMask

/-- The mark mask, read only at the old zero positions, avoids 110. -/
def LegalMask (k : Nat) (selected : Nat → Prop) : Prop :=
  ∀ i j l, i<j → j<l → l<k → selected i → selected j → selected l

theorem boundedLeast (p : Nat → Prop) (n : Nat) (h : ∃ i, i<n ∧ p i) :
    ∃ a, a<n ∧ p a ∧ ∀ j, j<a → ¬p j := by
  classical
  induction n with
  | zero => obtain ⟨i,hi,_⟩ := h; omega
  | succ n ih =>
    by_cases hex : ∃ i, i<n ∧ p i
    · obtain ⟨a,ha,ha2,hh⟩ := ih hex
      exact ⟨a, by omega, ha2, hh⟩
    · obtain ⟨i,hi,hs⟩ := h
      have hi' : i=n := by
        have hge : ¬ i<n := fun w => hex ⟨i,w,hs⟩
        omega
      exact ⟨n,by omega,hi' ▸ hs,fun j hj hpr => hex ⟨j,hj,hpr⟩⟩

/-- Exactly one optional index before a terminal interval. If there is
no selected index the terminal option is absent altogether. -/
def Normal (k : Nat) (sel : Nat → Prop) : Prop :=
  (∀ i<k, ¬sel i) ∨
  ∃ a b, a < b ∧ b≤k ∧ ∀ i<k, sel i ↔ i=a ∨ b≤i

theorem legal_normal (k : Nat) (sel : Nat → Prop) :
    LegalMask k sel ↔ Normal k sel := by
  classical
  constructor
  · intro h
    by_cases any : ∃ i, i<k ∧ sel i
    · obtain ⟨a,ha,hsa,amin⟩ := boundedLeast sel k any
      by_cases second : ∃ b, b<k ∧ a<b ∧ sel b
      · obtain ⟨b,hbk,⟨hab,hsb⟩,bmin⟩ := boundedLeast (fun b => a<b ∧ sel b) k second
        refine Or.inr ⟨a,b,hab,by omega, ?_⟩
        intro i hi
        constructor
        · intro his
          by_cases hia : i=a
          · exact Or.inl hia
          · right
            by_cases hb : b≤i
            · exact hb
            · have hai : a<i := by
                have hlt : ¬i<a := fun x => amin i x his
                omega
              exact False.elim ((bmin i (by omega)) ⟨hai,his⟩)
        · rintro (rfl | hbi)
          · exact hsa
          · by_cases eq : b=i
            · exact eq ▸ hsb
            · exact h a b i hab (by omega) hi hsa hsb
      · refine Or.inr ⟨a,k,ha,by omega,?_⟩
        intro i hi
        constructor
        · intro hs
          by_cases eq : i=a
          · exact Or.inl eq
          · have hlt : ¬i<a := fun hv => amin i hv hs
            exact False.elim (second ⟨i,hi,by omega,hs⟩)
        · rintro (rfl | hnov)
          · exact hsa
          · omega
    · exact Or.inl (fun i hi hs => any ⟨i,hi,hs⟩)
  · rintro (empty | ⟨a,b,hab,hbk,rep⟩) i j l hij hjl hl hi hj
    · exact False.elim (empty i (by omega) hi)
    · have hri := (rep i (by omega)).mp hi
      have hrj := (rep j (by omega)).mp hj
      apply (rep l hl).mpr
      right
      rcases hrj with he | he
      · rcases hri with hi0 | hi0 <;> omega
      · omega

theorem normal_parameters_unique (k : Nat) (sel : Nat → Prop)
    (a b a' b' : Nat) (hab : a<b) (hab' : a'<b') (hb : b≤k) (hb' : b'≤k)
    (rep : ∀ i<k, sel i ↔ i=a ∨ b≤i)
    (rep' : ∀ i<k, sel i ↔ i=a' ∨ b'≤i) : a=a' ∧ b=b' := by
  have ha : a<k := by omega
  have ha' : a'<k := by omega
  have sa := (rep a ha).mpr (Or.inl rfl)
  have sa' := (rep' a' ha').mpr (Or.inl rfl)
  have fa := (rep' a ha).mp sa
  have fa' := (rep a' ha').mp sa'
  have eq : a=a' := by rcases fa with f|f <;> rcases fa' with f'|f' <;> omega
  subst a'
  refine ⟨rfl,?_⟩
  by_cases lt : b<b'
  · have sb := (rep b (by omega)).mpr (Or.inr (Nat.le_refl b))
    rcases (rep' b (by omega)).mp sb with g|g <;> omega
  · by_cases lt' : b'<b
    · have sb := (rep' b' (by omega)).mpr (Or.inr (Nat.le_refl b'))
      rcases (rep b' (by omega)).mp sb with g|g <;> omega
    · omega

end PoweredCatalan.PromotionMask
