import AWGNBlockUniformBounds

namespace AwgnCompletion
open AwgnFieldProjection (finSum finSum_scale dot dot_comm dot_add_right)
local notation "R" => RatCompletion

theorem dot_scale_right_real {d : Nat} (x y : Fin d→R) (a : R) :
    dot x (fun j=>a*y j)=a*dot x y := by
  unfold dot
  rw [←finSum_scale]
  congr
  funext j
  grind

theorem dot_scale_left_real {d : Nat} (x y : Fin d→R) (a : R) :
    dot (fun j=>a*x j) y=a*dot x y := by
  rw [dot_comm,dot_scale_right_real,dot_comm]

theorem normal_decomposition_dot {d : Nat} (z p q : Fin d→R) (a b : R)
    (hp : dot z p=0) (hq : dot z q=0) :
    dot (fun j=>a*z j+p j) (fun j=>b*z j+q j)
      = a*b*dot z z+dot p q := by
  rw [dot_add_right,dot_scale_right_real,dot_comm (fun j=>a*z j+p j) z,
    dot_add_right,dot_scale_right_real,hp,dot_comm (fun j=>a*z j+p j) q,
    dot_add_right,dot_scale_right_real,dot_comm q z,hq,dot_comm q p]
  grind

theorem rank_one_relative_score_error {d : Nat} (z p q : Fin d→R) (s a b Q e v : R)
    (hs : 0<s) (hv : 0<v) (hZ : v≤dot z z)
    (hp : dot z p=0) (hq : dot z q=0)
    (hpa : ∀ i,-(e*realAbs a+Q/s)≤p i ∧ p i≤e*realAbs a+Q/s)
    (hqb : ∀ i,-(e*realAbs b+Q/s)≤q i ∧ q i≤e*realAbs b+Q/s) :
    let scale := s*dot z z
    let score := s*dot (fun j=>a*z j+p j) (fun j=>b*z j+q j)
    let η := (d:R)*e*e/v
    let ζ := (d:R)*(e*Q*(realAbs a+realAbs b)+Q*Q/s)
    scale*a*b-η*(scale*realAbs a*realAbs b)-ζ≤score ∧
      score≤scale*a*b+η*(scale*realAbs a*realAbs b)+ζ := by
  intro scale score η ζ
  have H : score=scale*a*b+s*dot p q := by
    dsimp [score,scale]
    rw [normal_decomposition_dot z p q a b hp hq]
    grind
  have E := scaled_transverse_error p q s e (realAbs a) (realAbs b) Q hs hpa hqb
  have F : (d:R)*e*e*(s*realAbs a*realAbs b) ≤ η*(scale*realAbs a*realAbs b) := by
    have hd : 0≤(d:R) := by
      change ofRat 0 ≤ ofRat (d:Rat)
      apply (rat_le_iff 0 (d:Rat)).mpr
      exact_mod_cast Nat.zero_le d
    have hηv : η*v=(d:R)*e*e := AwgnFieldToolkit.div_mul_cancel (by grind)
    have hsq : 0≤e*e := by
      by_cases H : 0≤e
      · exact AwgnFieldToolkit.mul_nonneg H H
      · have T := AwgnFieldToolkit.mul_nonneg (a:= -e) (b:= -e) (by grind) (by grind)
        grind
    have hη : 0≤η := by
      by_cases H : 0≤η
      · exact H
      · exfalso
        have J := AwgnFieldToolkit.mul_pos hv (show 0< -η by grind)
        have H := AwgnFieldToolkit.mul_nonneg hd hsq
        grind
    have L := AwgnFieldToolkit.mul_le_mul_of_nonneg_left hZ hη
    rw [hηv] at L
    have H := AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt hs) (realAbs_bounds a).1) (realAbs_bounds b).1
    have T := AwgnFieldToolkit.mul_le_mul_of_nonneg_right L H
    dsimp only [scale]
    grind
  rw [H]
  have Eq : (d:R)*(e*e*(s*realAbs a*realAbs b)+e*Q*(realAbs a+realAbs b)+Q*Q/s)=
      (d:R)*e*e*(s*realAbs a*realAbs b)+ζ := by dsimp [ζ];grind
  rw [Eq] at E
  constructor <;> grind

theorem same_sign_relative_score_caps (s a b η ζ C score : R)
    (hs : 0≤s) (hη : η≤1/2)
    (ha : 0≤a ∧ 0≤b ∨ a≤0 ∧ b≤0)
    (hlo : s*a*b-η*(s*realAbs a*realAbs b)-ζ≤score)
    (hhi : score≤C) : s*realAbs a*realAbs b≤2*(C+ζ) := by
  have E : a*b=realAbs a*realAbs b := by
    unfold realAbs
    rcases ha with ⟨ha,hb⟩|⟨ha,hb⟩
    · simp [ha,hb]
    · split <;> split <;> grind
  have J : s*a*b=s*realAbs a*realAbs b := by
    have T := congrArg (fun x : R=>s*x) E
    grind
  rw [J] at hlo
  have hp := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg hs
    (realAbs_bounds a).1) (realAbs_bounds b).1
  exact nonnegative_product_bound _ _ _ _ _ hp hη hlo hhi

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
