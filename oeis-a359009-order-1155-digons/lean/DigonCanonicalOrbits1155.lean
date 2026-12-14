import Lean

namespace DigonCanonicalOrbits1155

abbrev Chord := Nat × Nat
abbrev CirclePair := Chord × Chord

def chord (a b : Nat) : Chord :=
  let x := a % 1155
  let y := b % 1155
  (min x y, max x y)

def rotate (a b k : Nat) : Chord := chord (a+k) (b+k)

def liftA (k : Nat) : CirclePair := (rotate 0 22 k, rotate 214 1153 k)
def liftB (k : Nat) : CirclePair := (rotate 0 22 k, rotate 24 963 k)

def lifts : List CirclePair :=
  (List.range 1155).map liftA ++ (List.range 1155).map liftB

theorem rotate_short_injective {k l : Nat} (hk : k < 1155) (hl : l < 1155)
    (h : rotate 0 22 k = rotate 0 22 l) : k = l := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [rotate, chord, Nat.zero_add, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at h₁ h₂
  omega

theorem different_long_chords {k : Nat} (_hk : k < 1155) :
    rotate 214 1153 k ≠ rotate 24 963 k := by
  intro h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [rotate, chord] at h₁ h₂
  omega

theorem orbit_map_nodup (f : Nat → CirclePair)
    (hf : ∀ k, (f k).1 = rotate 0 22 k) :
    ((List.range 1155).map f).Nodup := by
  apply List.pairwise_map.mpr
  exact (List.nodup_range (n := 1155)).imp_of_mem (by
    intro k l hk hl hne eq
    apply hne
    apply rotate_short_injective (List.mem_range.mp hk) (List.mem_range.mp hl)
    simpa only [hf] using congrArg Prod.fst eq)

theorem lifts_nodup : lifts.Nodup := by
  apply List.nodup_append.mpr
  refine ⟨orbit_map_nodup liftA (fun _ => rfl), orbit_map_nodup liftB (fun _ => rfl), ?_⟩
  intro a ha b hb
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hb
  intro eq
  have hh := rotate_short_injective (List.mem_range.mp hk) (List.mem_range.mp hl)
    (show rotate 0 22 k = rotate 0 22 l from congrArg Prod.fst eq)
  subst l
  exact different_long_chords (List.mem_range.mp hk) (congrArg Prod.snd eq)

theorem eraseDups_of_noDuplicates
    {α : Type} [BEq α] [LawfulBEq α] (l : List α) (h : l.Nodup) :
    l.eraseDups = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      obtain ⟨hnot,htail⟩ := List.nodup_cons.mp h
      have hf : (l.filter fun z => !z == a) = l := by
        apply List.filter_eq_self.mpr
        intro z hz
        have hne : z ≠ a := fun eq => hnot (eq ▸ hz)
        simpa using hne
      rw [List.eraseDups_cons, hf, ih htail]

theorem lifted_pair_count : lifts.eraseDups.length = 2310 := by
  rw [eraseDups_of_noDuplicates lifts lifts_nodup]
  simp [lifts]

theorem reflection_of_large_chord : chord (22+1155-214) (22+1155-1153) = chord 24 963 := by
  decide


#print axioms lifted_pair_count
end DigonCanonicalOrbits1155
