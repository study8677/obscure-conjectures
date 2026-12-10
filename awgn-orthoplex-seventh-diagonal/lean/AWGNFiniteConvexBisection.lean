import AWGNCompletionSquareRoot
import AWGNSpanningTailAssembly

namespace AwgnCompletion
local notation "R" => RatCompletion

noncomputable def lowerValueStep {α : Type} (f : α→R) (p : R×R) : R×R := by
  classical
  let m := (p.1+p.2)/2
  exact if ∃ x,f x≤m then (p.1,m) else (m,p.2)

noncomputable def lowerValueBracket {α : Type} (f : α→R) (L U : R) : Nat→R×R
  | 0 => (L,U)
  | n+1 => lowerValueStep f (lowerValueBracket f L U n)

theorem lower_value_step {α : Type} (f : α→R) (p : R×R)
    (lo : ∀ x,p.1≤f x) (hi : ∃ x,f x≤p.2) :
    let q := lowerValueStep f p
    ((∀ x,q.1≤f x) ∧ ∃ x,f x≤q.2) ∧
    p.1≤q.1 ∧ q.2≤p.2 ∧ q.2-q.1=(p.2-p.1)/2 := by
  classical
  intro q
  let m := (p.1+p.2)/2
  obtain ⟨x,hx⟩ := hi
  have lr := AwgnFieldToolkit.le_trans (lo x) hx
  have ml : p.1≤m := by dsimp [m];grind
  have mh : m≤p.2 := by dsimp [m];grind
  by_cases h : ∃ x,f x≤m
  · have eq : q=(p.1,m) := by unfold q lowerValueStep;dsimp only;rw [ite_eq_left h]
    rw [eq]
    refine ⟨⟨lo,h⟩,AwgnFieldToolkit.le_refl,mh,?_⟩
    dsimp [m];grind
  · have eq : q=(m,p.2) := by unfold q lowerValueStep;dsimp only;rw [ite_eq_right h]
    rw [eq]
    refine ⟨⟨fun y=>?_,⟨x,hx⟩⟩,ml,AwgnFieldToolkit.le_refl,?_⟩
    · have N : ¬f y≤m := fun H=>h ⟨y,H⟩
      grind only
    · dsimp [m];grind

theorem lower_value_bracket_valid {α : Type} (f : α→R) (L U : R)
    (lo : ∀ x,L≤f x) (hi : ∃ x,f x≤U) (n : Nat) :
    let p := lowerValueBracket f L U n
    (∀ x,p.1≤f x) ∧ ∃ x,f x≤p.2 := by
  induction n with
  | zero => exact ⟨lo,hi⟩
  | succ n ih => exact (lower_value_step f _ ih.1 ih.2).1

/-- A nonempty family of real values bounded below admits a sequence
approaching a common lower bound. No external completeness axiom is used. -/
theorem approx_infimum_by_values {α : Type} (f : α→R) (L U : R)
    (lo : ∀ x,L≤f x) (hi : ∃ x,f x≤U) :
    ∃ a:R, (∀ x,a≤f x) ∧ ∃ w : Nat→α,RealConverges (fun t=>f (w t)) a := by
  let l := fun n=>(lowerValueBracket f L U n).1
  let h := fun n=>(lowerValueBracket f L U n).2
  have val n : (∀ x,l n≤f x) ∧ ∃ x,f x≤h n := lower_value_bracket_valid f L U lo hi n
  have step n : l n≤l (n+1) ∧ h (n+1)≤h n ∧ h (n+1)-l (n+1)=(h n-l n)/2 :=
    (lower_value_step f _ (val n).1 (val n).2).2
  have lm i j (ij : i≤j) : l i≤l j := by
    induction ij with
    | refl => exact AwgnFieldToolkit.le_refl
    | @step j hj ih => exact AwgnFieldToolkit.le_trans ih (step j).1
  have hm i j (ij : i≤j) : h j≤h i := by
    induction ij with
    | refl => exact AwgnFieldToolkit.le_refl
    | @step j hj ih => exact AwgnFieldToolkit.le_trans (step j).2.1 ih
  have ord n : l n≤h n := by
    obtain ⟨x,hx⟩ := (val n).2
    exact AwgnFieldToolkit.le_trans ((val n).1 x) hx
  have lb n : l n≤U := AwgnFieldToolkit.le_trans (ord n) (hm 0 n (by omega))
  have hb n : -h n≤ -L := by have P:=lm 0 n (by omega);have Q:=ord n;change L≤l n at P;grind only
  obtain ⟨a,ha⟩ := monotone_bounded_real_converges l U lm lb
  obtain ⟨b',hb'⟩ := monotone_bounded_real_converges (fun n=> -h n) (-L)
    (fun i j ij=>by have J:=hm i j ij;grind only) hb
  let b := -b'
  have hL : RealConverges h b := by
    have J := limit_neg _ _ hb'
    have E : (fun n=> - -h n)=h := by funext n;grind only
    rwa [E] at J
  have Z := limit_sub _ _ _ _ hL ha
  have N := limit_sub _ _ _ _ (convergence_after_common_tail _ _ hL 1) (convergence_after_common_tail _ _ ha 1)
  have D := limit_mul _ _ _ _ Z (limit_const ((1:R)/2))
  have E : (fun n=>h (n+1)-l (n+1))=(fun n=>(h n-l n)*((1:R)/2)) := by
    funext n
    rw [(step n).2.2]
    grind only
  rw [E] at N
  have D' := limit_unique _ _ _ N D
  have ba : b=a := by grind
  have hA : RealConverges h a := ba ▸ hL
  let w := fun n=>Classical.choose ((val n).2)
  have wU n : f (w n)≤h n := Classical.choose_spec ((val n).2)
  refine ⟨a,fun x=>limit_preserves_le _ _ _ _ ha (limit_const (f x)) ⟨0,fun n _=>(val n).1 x⟩,w,?_⟩
  intro ε ep
  obtain ⟨N,HN⟩ := ha ε ep
  obtain ⟨M,HM⟩ := hA ε ep
  refine ⟨N+M,fun t ht=>?_⟩
  have A := HN t (by omega)
  have B := HM t (by omega)
  have C := (val t).1 (w t)
  have D := wU t
  exact ⟨by grind only,by grind only⟩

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
