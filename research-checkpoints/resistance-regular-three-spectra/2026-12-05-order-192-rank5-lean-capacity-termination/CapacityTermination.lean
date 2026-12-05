import Lean

namespace RankFiveCapacityTermination

def mass {ι : Type} (keys : List ι) (cap : ι → Nat) : Nat :=
  (keys.map cap).sum

theorem mass_mono {ι : Type} (keys : List ι) {new old : ι → Nat}
    (h : ∀ i, new i ≤ old i) : mass keys new ≤ mass keys old := by
  induction keys with
  | nil => simp [mass]
  | cons k ks ih =>
      simpa only [mass, List.map_cons, List.sum_cons] using Nat.add_le_add (h k) ih

theorem mass_strict {ι : Type} {keys : List ι} {new old : ι → Nat}
    (h : ∀ i, new i ≤ old i) (j : ι) (mem : j ∈ keys) (hj : new j < old j) :
    mass keys new < mass keys old := by
  induction keys with
  | nil => simp at mem
  | cons k ks ih =>
      rcases List.mem_cons.mp mem with eq | incl
      · subst k
        have tail := mass_mono ks h
        change new j + mass ks new < old j + mass ks old
        omega
      · have tail := ih incl
        have head := h k
        change new k + mass ks new < old k + mass ks old
        omega

theorem strict_of_change {ι : Type} {keys : List ι} {new old : ι → Nat}
    (cover : ∀ i, i ∈ keys) (h : ∀ i, new i ≤ old i) (hn : new ≠ old) :
    mass keys new < mass keys old := by
  classical
  have hw : ∃ i, new i ≠ old i := by
    apply Classical.byContradiction
    intro no
    apply hn
    funext i
    apply Classical.byContradiction
    intro diff
    exact no ⟨i, diff⟩
  obtain ⟨i, diff⟩ := hw
  exact mass_strict h i (cover i) (Nat.lt_of_le_of_ne (h i) diff)

def iterate {α : Type} (step : α → α) (initial : α) : Nat → α
  | 0 => initial
  | n + 1 => step (iterate step initial n)

theorem progress_uses_budget {ι : Type} {keys : List ι} (cover : ∀ i, i ∈ keys)
    (step : (ι → Nat) → ι → Nat) (down : ∀ cap i, step cap i ≤ cap i)
    (initial : ι → Nat) (n : Nat)
    (hne : ∀ k < n, step (iterate step initial k) ≠ iterate step initial k) :
    mass keys (iterate step initial n) + n ≤ mass keys initial := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
      have hlt := strict_of_change cover (down (iterate step initial n))
        (hne n (Nat.lt_succ_self n))
      have hprev := ih (fun k hk => hne k (Nat.lt_trans hk (Nat.lt_succ_self n)))
      change mass keys (step (iterate step initial n)) + (n + 1) ≤ mass keys initial
      omega

theorem stationary_within_initial_sum {ι : Type} {keys : List ι}
    (cover : ∀ i, i ∈ keys) (step : (ι → Nat) → ι → Nat)
    (down : ∀ cap i, step cap i ≤ cap i) (initial : ι → Nat) :
    ∃ k ≤ mass keys initial, step (iterate step initial k) = iterate step initial k := by
  classical
  apply Classical.byContradiction
  intro no
  have hne : ∀ k < mass keys initial + 1,
      step (iterate step initial k) ≠ iterate step initial k := by
    intro k hk he
    exact no ⟨k, Nat.lt_succ_iff.mp hk, he⟩
  have h := progress_uses_budget cover step down initial (mass keys initial + 1) hne
  omega

end RankFiveCapacityTermination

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
