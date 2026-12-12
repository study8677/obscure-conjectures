import Lean

namespace A238822.AxisCatalogue

def SameAxis (n i j : Int) : Prop := (3*n)∣(i-j)

def Separated (n i j : Int) : Prop := (3*n)∣(j-i-2*n) ∨ (3*n)∣(j-i+2*n)

theorem same_iff_mod {n i j : Int} : SameAxis n i j ↔ i%(3*n)=j%(3*n) := by
  exact Int.dvd_iff_emod_eq_zero.trans Int.emod_eq_emod_iff_emod_sub_eq_zero.symm

theorem mod_same {n i j : Int} (h : SameAxis n i j) : i%n=j%n := by
  obtain ⟨m,hm⟩ := h
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.2
  exact Int.emod_eq_zero_of_dvd ⟨3*m,by grind⟩

theorem separated_spec {n i j : Int} (hn : 0<n) (h : Separated n i j) :
    j%n=i%n ∧ ¬SameAxis n j i := by
  have work (k : Int) (h0 : k=2 ∨ k= -2) (hd : (3*n)∣(j-i-k*n)) :
      j%n=i%n ∧ ¬SameAxis n j i := by
    obtain ⟨m,hm⟩ := hd
    constructor
    · apply Int.emod_eq_emod_iff_emod_sub_eq_zero.2
      exact Int.emod_eq_zero_of_dvd ⟨3*m+k,by grind⟩
    · intro h
      obtain ⟨t,ht⟩ := h
      have he : n*(3*(t-m)-k)=0 := by grind
      have h2 : 3*(t-m)-k=0 := (Int.mul_eq_zero.mp he).resolve_left (by omega)
      omega
  rcases h with h|h
  · exact work 2 (.inl rfl) (by simpa using h)
  · exact work (-2) (.inr rfl) (by rw [show j-i-(-2)*n=j-i+2*n by omega]; exact h)

def slots (n t : Int) (p : Int) : Int := t+(2*n)*p

theorem same_slot {n t i : Int} (_hn : 0<n) (ht : 0≤t ∧ t<n) (hi : i%n=t) :
    SameAxis n i (slots n t 0) ∨ SameAxis n i (slots n t 1) ∨ SameAxis n i (slots n t 2) := by
  obtain ⟨d,hd⟩ : n∣(i-t) := Int.dvd_iff_emod_eq_zero.2 (by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.1
    rw [hi,Int.emod_eq_of_lt ht.1 ht.2])
  have hdP := Int.emod_nonneg d (show (3:Int)≠0 by decide)
  have hdB := Int.emod_lt_of_pos d (show (0:Int)<3 by decide)
  have hdE := Int.emod_add_mul_ediv d 3
  have aux (p : Int) (h : d%3=2*p % 3) : SameAxis n i (slots n t p) := by
    obtain ⟨k,hk⟩ : (3:Int)∣(d-2*p) := Int.dvd_iff_emod_eq_zero.2
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h)
    exact ⟨k,by unfold slots; grind⟩
  by_cases h0 : d%3=0
  · exact Or.inl (aux 0 h0)
  by_cases h1 : d%3=1
  · exact Or.inr (Or.inr (aux 2 h1))
  · exact Or.inr (Or.inl (aux 1 (by omega)))

theorem same_trans {n i j k : Int} (h1 : SameAxis n i j) (h2 : SameAxis n j k) :
    SameAxis n i k := same_iff_mod.2 ((same_iff_mod.1 h1).trans (same_iff_mod.1 h2))

theorem same_symm {n i j : Int} (h : SameAxis n i j) : SameAxis n j i :=
  same_iff_mod.2 (same_iff_mod.1 h).symm

theorem three_slots {n i j k : Int} (hn : 0<n)
    (ij : Separated n i j) (jk : Separated n j k) (ki : Separated n k i) :
    let t := i%n
    let A := SameAxis n i
    let B := SameAxis n j
    let C := SameAxis n k
    let q := slots n t
    (A (q 0) ∧ B (q 1) ∧ C (q 2)) ∨
    (A (q 0) ∧ B (q 2) ∧ C (q 1)) ∨
    (A (q 1) ∧ B (q 0) ∧ C (q 2)) ∨
    (A (q 1) ∧ B (q 2) ∧ C (q 0)) ∨
    (A (q 2) ∧ B (q 0) ∧ C (q 1)) ∨
    (A (q 2) ∧ B (q 1) ∧ C (q 0)) := by
  dsimp only
  obtain ⟨hjm,hji⟩ := separated_spec hn ij
  obtain ⟨hkm,hkj⟩ := separated_spec hn jk
  obtain ⟨_,hik⟩ := separated_spec hn ki
  have tb : 0≤i%n ∧ i%n<n := ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hn⟩
  rcases same_slot hn tb (show i%n=i%n from rfl) with I|I|I <;>
    rcases same_slot hn tb hjm with J|J|J <;>
    rcases same_slot hn tb (hkm.trans hjm) with K|K|K
  all_goals
    first
    | exact .inl ⟨I,J,K⟩
    | exact .inr (.inl ⟨I,J,K⟩)
    | exact .inr (.inr (.inl ⟨I,J,K⟩))
    | exact .inr (.inr (.inr (.inl ⟨I,J,K⟩)))
    | exact .inr (.inr (.inr (.inr (.inl ⟨I,J,K⟩))))
    | exact .inr (.inr (.inr (.inr (.inr ⟨I,J,K⟩))))
    | exact False.elim (hji (same_trans J (same_symm I)))
    | exact False.elim (hkj (same_trans K (same_symm J)))
    | exact False.elim (hik (same_trans I (same_symm K)))

theorem slot_unique {n i j p q : Int} (hn : 0<n)
    (ib : 0≤i ∧ i<n) (jb : 0≤j ∧ j<n) (pb : 0≤p ∧ p≤2) (qb : 0≤q ∧ q≤2)
    (h : SameAxis n (slots n i p) (slots n j q)) : i=j ∧ p=q := by
  have aux (v w : Int) (hw : 0≤v ∧ v<n) : slots n v w % n = v := by
    have H : n∣(slots n v w-v) := ⟨2*w,by unfold slots; grind⟩
    have ee := Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd H)
    rwa [Int.emod_eq_of_lt hw.1 hw.2] at ee
  have hm := mod_same h
  rw [aux i p ib,aux j q jb] at hm
  refine ⟨hm,?_⟩
  obtain ⟨k,hk⟩ := h
  unfold slots at hk
  have e : n*(2*(p-q)-3*k)=0 := by grind
  have ee := (Int.mul_eq_zero.mp e).resolve_left (show n≠0 by omega)
  omega

end A238822.AxisCatalogue
