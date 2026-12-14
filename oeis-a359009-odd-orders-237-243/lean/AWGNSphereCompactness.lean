import RationalCompletionCompactness
import OrderedFieldTensorSum
import OrderedFieldConnectedGram

namespace AwgnSphere

open AwgnCompletion
open AwgnBisection (StrictSteps strict_steps_mono strict_steps_ge_id)
open AwgnFieldProjection (finSum dot finSum_single finSum_le dot_self_nonneg)

local notation "R" => RatCompletion

theorem unit_coordinate_bound {d : Nat} (v : Fin d → R) (hv : dot v v=1) :
    ∀ i, -1≤v i ∧ v i≤1 := by
  classical
  intro i
  have h : (v i)*(v i)≤dot v v := by
    rw [← finSum_single (fun j=>v j*v j) i]
    unfold dot
    apply finSum_le
    intro j
    by_cases hf : j=i
    · simp [hf]
    · simp only [hf,↓reduceIte]
      by_cases hh : 0≤v j
      · exact AwgnFieldToolkit.mul_nonneg hh hh
      · have H : 0≤-(v j) := by grind
        have P := AwgnFieldToolkit.mul_nonneg H H
        grind
  rw [hv] at h
  constructor
  · by_cases H : -1≤v i
    · exact H
    have A : 1 < -(v i) := by grind
    have Hpos : 0 < -(v i) := by grind
    have B := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right A Hpos
    grind
  · by_cases H : v i≤1
    · exact H
    have Hpos : 0<v i := by grind
    have B := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right (show 1<v i by grind) Hpos
    grind

theorem unit_sphere_code_subsequence {m d : Nat} (x : Nat→Fin m→Fin d→R)
    (h : ∀ n i, dot (x n i) (x n i)=1) :
    ∃ s : Nat→Nat, StrictSteps s ∧ ∃ y : Fin m→Fin d→R,
      ∀ i j, RealConverges (fun n=>x (s n) i j) (y i j) := by
  induction m with
  | zero =>
    refine ⟨id, (fun n=>Nat.lt_succ_self n), Fin.elim0,?_⟩
    intro i
    exact Fin.elim0 i
  | succ m ih =>
    let head : Nat→Fin d→R := fun n=>x n 0
    obtain ⟨a,ha,A,HA⟩ := unit_cube_sequential_compactness head
      (fun n=>unit_coordinate_bound (x n 0) (h n 0))
    let tail : Nat→Fin m→Fin d→R := fun n i=>x (a n) i.succ
    obtain ⟨b,hb,B,HB⟩ := ih tail (fun n i=>h (a n) i.succ)
    refine ⟨fun n=>a (b n),?_,Fin.cases A B,?_⟩
    · intro n
      have h0 := hb n
      have h1 := strict_steps_mono a ha (b n+1) (b (n+1)) (by omega)
      exact Nat.lt_of_lt_of_le (ha (b n)) h1
    · intro i
      refine Fin.cases ?_ HB i
      intro j ε he
      obtain ⟨N,H⟩ := HA j ε he
      refine ⟨N,?_⟩
      intro n hn
      exact H (b n) (Nat.le_trans hn (strict_steps_ge_id b hb n))

end AwgnSphere

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
