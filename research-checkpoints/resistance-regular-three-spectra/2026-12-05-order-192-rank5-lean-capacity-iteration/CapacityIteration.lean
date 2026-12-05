import Lean

namespace RankFiveCapacity

def envelope {ι : Type} (patterns : List (ι → Nat)) (i : ι) : Nat :=
  (patterns.map (fun p => p i)).foldr max 0

def fits {ι : Type} (actual cap : ι → Nat) : Prop :=
  ∀ i, actual i ≤ cap i

def tighten {ι : Type} (patterns : List (ι → Nat)) (cap : ι → Nat) (i : ι) : Nat :=
  min (cap i) (envelope patterns i)

theorem envelope_cons {ι : Type} (p : ι → Nat) (ps : List (ι → Nat)) (i : ι) :
    envelope (p :: ps) i = max (p i) (envelope ps i) :=
  rfl

theorem le_envelope {ι : Type} {p : ι → Nat} {ps : List (ι → Nat)}
    (h : p ∈ ps) (i : ι) : p i ≤ envelope ps i := by
  induction ps with
  | nil => simp at h
  | cons q qs ih =>
      rw [envelope_cons]
      rcases List.mem_cons.mp h with h | h
      · subst q
        exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem tighten_le {ι : Type} (ps : List (ι → Nat)) (cap : ι → Nat) :
    fits (tighten ps cap) cap := by
  intro i
  exact Nat.min_le_left _ _

theorem preserves_fit {ι : Type} {actual cap : ι → Nat} {ps : List (ι → Nat)}
    (h : fits actual cap) (witness : ∃ p ∈ ps, fits actual p) :
    fits actual (tighten ps cap) := by
  obtain ⟨p, hp, bound⟩ := witness
  intro i
  exact Nat.le_min.mpr ⟨h i, Nat.le_trans (bound i) (le_envelope hp i)⟩

def propagate {ι : Type} (step : (ι → Nat) → ι → Nat) (cap : ι → Nat) : Nat → ι → Nat
  | 0 => cap
  | n + 1 => step (propagate step cap n)

theorem valid_after_any_round {ι : Type} {actual initial : ι → Nat}
    (patterns : (ι → Nat) → List (ι → Nat))
    (h : fits actual initial)
    (witness : ∀ cap, fits actual cap → ∃ p ∈ patterns cap, fits actual p)
    (rounds : Nat) :
    fits actual (propagate (fun cap => tighten (patterns cap) cap) initial rounds) := by
  induction rounds with
  | zero => exact h
  | succ n ih => exact preserves_fit ih (witness _ ih)

theorem no_patterns_excludes {ι : Type} {actual initial : ι → Nat}
    (patterns : (ι → Nat) → List (ι → Nat))
    (h : fits actual initial)
    (witness : ∀ cap, fits actual cap → ∃ p ∈ patterns cap, fits actual p)
    (rounds : Nat)
    (hn : patterns (propagate (fun cap => tighten (patterns cap) cap) initial rounds) = []) :
    False := by
  obtain ⟨p, hp, _⟩ := witness _ (valid_after_any_round patterns h witness rounds)
  simp [hn] at hp

theorem successive_decrease {ι : Type} (patterns : (ι → Nat) → List (ι → Nat))
    (initial : ι → Nat) (n : Nat) :
    fits (propagate (fun cap => tighten (patterns cap) cap) initial (n + 1))
         (propagate (fun cap => tighten (patterns cap) cap) initial n) :=
  tighten_le _ _

end RankFiveCapacity

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let localNames := env.constants.foldStage2
    (fun ns name _ => if env.isImportedConst name then ns else ns.push name) (#[] : Array Name)
  let permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in localNames do
    for a in (← collectAxioms n) do
      unless permitted.contains a do
        throwError "Nonstandard proof assumption {a} in {n}"
  logInfo m!"Recursively audited {localNames.size} local declarations."
