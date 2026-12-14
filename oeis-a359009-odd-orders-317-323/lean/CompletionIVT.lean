import AWGNCompletionSquareRoot

namespace A359IVT
open AwgnCompletion
local notation "R" => RatCompletion

def SeqContinuous (f : R → R) : Prop :=
  ∀ (x : Nat → R) (a : R), RealConverges x a → RealConverges (fun n => f (x n)) (f a)

noncomputable def step (f : R → R) (p : R × R) : R × R := by
  classical
  let m := (p.1+p.2)/2
  exact if f m ≤ 0 then (m,p.2) else (p.1,m)

noncomputable def chain (f : R → R) (a b : R) : Nat → R × R
  | 0 => (a,b)
  | n+1 => step f (chain f a b n)

theorem step_spec (f : R → R) (p : R × R)
    (ho : p.1≤p.2) (ha : f p.1≤0) (hb : 0≤f p.2) :
    let q := step f p
    (q.1≤q.2 ∧ f q.1≤0 ∧ 0≤f q.2) ∧
      p.1≤q.1 ∧ q.2≤p.2 ∧ q.2-q.1=(p.2-p.1)/2 := by
  classical
  intro q
  let m := (p.1+p.2)/2
  have hma : p.1≤m := by dsimp [m];grind
  have hmb : m≤p.2 := by dsimp [m];grind
  by_cases h : f m≤0
  · have He : q=(m,p.2) := by unfold q step;dsimp only;rw [ite_eq_left h]
    rw [He]
    dsimp [m] at *
    grind
  · have He : q=(p.1,m) := by unfold q step;dsimp only;rw [ite_eq_right h]
    rw [He]
    dsimp [m] at *
    grind

theorem invariant (f : R → R) (a b : R) (ho : a≤b) (ha : f a≤0) (hb : 0≤f b)
    (n : Nat) :
    let p := chain f a b n
    a≤p.1 ∧ p.1≤p.2 ∧ p.2≤b ∧ f p.1≤0 ∧ 0≤f p.2 := by
  induction n with
  | zero => exact ⟨AwgnFieldToolkit.le_refl,ho,AwgnFieldToolkit.le_refl,ha,hb⟩
  | succ n ih =>
    have hs := step_spec f (chain f a b n) ih.2.1 ih.2.2.2.1 ih.2.2.2.2
    exact ⟨AwgnFieldToolkit.le_trans ih.1 hs.2.1,hs.1.1,
      AwgnFieldToolkit.le_trans hs.2.2.1 ih.2.2.1,hs.1.2.1,hs.1.2.2⟩

theorem ivt (f : R → R) (a b : R) (cont : SeqContinuous f)
    (ho : a≤b) (ha : f a≤0) (hb : 0≤f b) :
    ∃ c, a≤c ∧ c≤b ∧ f c=0 := by
  let lo := fun n=>(chain f a b n).1
  let hi := fun n=>(chain f a b n).2
  have J n := invariant f a b ho ha hb n
  have steps n :
      lo n≤lo (n+1) ∧ hi (n+1)≤hi n ∧ hi (n+1)-lo (n+1)=(hi n-lo n)/2 :=
    (step_spec f (chain f a b n) (J n).2.1 (J n).2.2.2.1 (J n).2.2.2.2).2
  have lm i j (h : i≤j) : lo i≤lo j := by
    induction h with
    | refl => exact AwgnFieldToolkit.le_refl
    | @step q _ ih => exact AwgnFieldToolkit.le_trans ih (steps q).1
  have hm i j (h : i≤j) : hi j≤hi i := by
    induction h with
    | refl => exact AwgnFieldToolkit.le_refl
    | @step q _ ih => exact AwgnFieldToolkit.le_trans (steps q).2.1 ih
  have hlo n : lo n≤b := AwgnFieldToolkit.le_trans (J n).2.1 (J n).2.2.1
  have hhi n : -hi n≤-a := by
    have t := AwgnFieldToolkit.le_trans (J n).1 (J n).2.1
    change a≤hi n at t
    grind
  obtain ⟨c,hc⟩ := monotone_bounded_real_converges lo b lm hlo
  obtain ⟨d0,hd0⟩ := monotone_bounded_real_converges (fun n => -hi n) (-a)
    (fun i j h=>by have G:=hm i j h;grind) hhi
  let d := -d0
  have hd : RealConverges hi d := by
    have G := limit_neg _ _ hd0
    have E : (fun n=> - -hi n)=hi := by funext n;grind
    rwa [E] at G
  have D := limit_sub _ _ _ _ hd hc
  have D' := limit_sub _ _ _ _
    (fun ε he=>by obtain ⟨N,H⟩ := hd ε he;exact ⟨N,fun i hi=>H _ (by omega)⟩ :
      RealConverges (fun n=>hi (n+1)) d)
    (fun ε he=>by obtain ⟨N,H⟩ := hc ε he;exact ⟨N,fun i hi=>H _ (by omega)⟩ :
      RealConverges (fun n=>lo (n+1)) c)
  have Dhalf := limit_mul _ _ _ _ D (limit_const ((1:R)/2))
  have E : (fun n=>hi (n+1)-lo (n+1))=(fun n=>(hi n-lo n)*((1:R)/2)) := by
    funext n
    rw [(steps n).2.2]
    grind
  rw [E] at D'
  have W := limit_unique _ _ _ D' Dhalf
  have eq : c=d := by grind
  have A := limit_preserves_le _ _ _ _ (limit_const a) hc ⟨0,fun n _ => (J n).1⟩
  have B := limit_preserves_le _ _ _ _ hc (limit_const b) ⟨0,fun n _ => hlo n⟩
  have F1 := limit_preserves_le _ _ _ _ (cont lo c hc) (limit_const (0:R))
    ⟨0,fun n _ => (J n).2.2.2.1⟩
  have F2 := limit_preserves_le _ _ _ _ (limit_const (0:R)) (cont hi d hd)
    ⟨0,fun n _ => (J n).2.2.2.2⟩
  exact ⟨c,A,B,by rw [← eq] at F2;grind⟩

end A359IVT
