import AWGNMonotoneConvergence
import AWGNLimitAlgebra

namespace AwgnCompletion
local notation "R" => RatCompletion

noncomputable def squareBracketStep (s : R) (p : R×R) : R×R := by
  classical
  let m := (p.1+p.2)/2
  exact if m*m≤s then (m,p.2) else (p.1,m)

noncomputable def squareBracket (s : R) : Nat→R×R
  | 0 => (0,s+1)
  | n+1 => squareBracketStep s (squareBracket s n)

theorem square_bracket_step (s : R) (p : R×R)
    (hlo : 0≤p.1) (hord : p.1≤p.2) (h₁ : p.1*p.1≤s) (h₂ : s≤p.2*p.2) :
    let q := squareBracketStep s p
    (0≤q.1 ∧ q.1≤q.2 ∧ q.1*q.1≤s ∧ s≤q.2*q.2) ∧
    p.1≤q.1 ∧ q.2≤p.2 ∧ q.2-q.1=(p.2-p.1)/2 := by
  classical
  intro q
  let m := (p.1+p.2)/2
  have mlo : p.1≤m := by dsimp [m];grind
  have mhi : m≤p.2 := by dsimp [m];grind
  have m0 : 0≤m := AwgnFieldToolkit.le_trans hlo mlo
  by_cases h : m*m≤s
  · have H : q=(m,p.2) := by unfold q squareBracketStep;dsimp only;rw [ite_eq_left h]
    rw [H]
    dsimp [m] at *
    grind
  · have H : q=(p.1,m) := by unfold q squareBracketStep;dsimp only;rw [ite_eq_right h]
    rw [H]
    dsimp [m] at *
    grind

theorem square_bracket_invariant (s : R) (hs : 0≤s) (n : Nat) :
    let p := squareBracket s n
    0≤p.1 ∧ p.1≤p.2 ∧ p.1*p.1≤s ∧ s≤p.2*p.2 := by
  induction n with
  | zero =>
    change 0≤(0:R) ∧ 0≤s+1 ∧ 0*0≤s ∧ s≤(s+1)*(s+1)
    have H := AwgnFieldToolkit.mul_nonneg hs hs
    grind
  | succ n ih =>
    exact (square_bracket_step s (squareBracket s n) ih.1 ih.2.1 ih.2.2.1 ih.2.2.2).1

theorem nonnegative_real_is_square (s : R) (hs : 0≤s) :
    ∃ t:R,0≤t ∧ t*t=s := by
  let lo := fun n=>(squareBracket s n).1
  let hi := fun n=>(squareBracket s n).2
  have step n :
      lo n≤lo (n+1) ∧ hi (n+1)≤hi n ∧ hi (n+1)-lo (n+1)=(hi n-lo n)/2 := by
    have H := square_bracket_invariant s hs n
    exact (square_bracket_step s (squareBracket s n) H.1 H.2.1 H.2.2.1 H.2.2.2).2
  have lm a b (h : a≤b) : lo a≤lo b := by
    induction h with
    | refl => exact AwgnFieldToolkit.le_refl
    | @step b hb ih => exact AwgnFieldToolkit.le_trans ih (step b).1
  have hm a b (h : a≤b) : hi b≤hi a := by
    induction h with
    | refl => exact AwgnFieldToolkit.le_refl
    | @step b hb ih => exact AwgnFieldToolkit.le_trans (step b).2.1 ih
  have lb n : lo n≤s+1 := by
    have H := square_bracket_invariant s hs n
    have G : hi n≤s+1 := hm 0 n (by omega)
    exact AwgnFieldToolkit.le_trans H.2.1 G
  have hb n : -hi n≤0 := by have P:=square_bracket_invariant s hs n;change 0≤lo n ∧ lo n≤hi n ∧ _ at P;grind
  obtain ⟨a,ha⟩ := monotone_bounded_real_converges lo (s+1) lm lb
  obtain ⟨b0,hb0⟩ := monotone_bounded_real_converges (fun n=> -hi n) 0
    (fun i j h=>by have G:=hm i j h;grind) hb
  let b := -b0
  have hbL : RealConverges hi b := by
    have G := limit_neg _ _ hb0
    have E : (fun n=> - -hi n)=hi := by funext n;grind
    rwa [E] at G
  have D := limit_sub _ _ _ _ hbL ha
  have D' := limit_sub _ _ _ _
    (fun ε he=>by obtain ⟨N,H⟩ := hbL ε he;exact ⟨N,fun i hi=>H _ (by omega)⟩ :
      RealConverges (fun n=>hi (n+1)) b)
    (fun ε he=>by obtain ⟨N,H⟩ := ha ε he;exact ⟨N,fun i hi=>H _ (by omega)⟩ :
      RealConverges (fun n=>lo (n+1)) a)
  have Dhalf := limit_mul _ _ _ _ D (limit_const ((1:R)/2))
  have H : (fun n=>hi (n+1)-lo (n+1))=(fun n=>(hi n-lo n)*((1:R)/2)) := by
    funext n
    rw [(step n).2.2]
    grind
  rw [H] at D'
  have E := limit_unique _ _ _ D' Dhalf
  have ab : a=b := by grind
  have Al := limit_mul _ _ _ _ ha ha
  have Bl := limit_mul _ _ _ _ hbL hbL
  have A := limit_preserves_le _ _ _ _ Al (limit_const s) ⟨0,fun n _=>(square_bracket_invariant s hs n).2.2.1⟩
  have B := limit_preserves_le _ _ _ _ (limit_const s) Bl ⟨0,fun n _=>(square_bracket_invariant s hs n).2.2.2⟩
  have P := limit_preserves_le _ _ _ _ (limit_const (0:R)) ha ⟨0,fun n _=>(square_bracket_invariant s hs n).1⟩
  exact ⟨a,P,by grind⟩

end AwgnCompletion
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
