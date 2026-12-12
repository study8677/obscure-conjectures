import AWGNTwoMacroLineRoutes
import AWGNCommonVirtualOwnerGauge

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left)

theorem relative_scaled_deficit_limit
    (U V w : Nat→R) (K L T : R)
    (E : RelativeScoreTail U V K)
    (w0 : ∀ t,0≤w t) (wL : RealConverges w T)
    (vu : RealConverges (fun t=>w t*V t) L) :
    RealConverges (fun t=>w t*(K-U t)) (T*K-L) := by
  obtain ⟨cap,a,b,a0,b0,aL,bL,err⟩ := E
  let X := fun t=>w t*(U t-K)
  let Y := fun t=>w t*(V t-K)
  have Yl : RealConverges Y (L-T*K) := by
    have H := limit_sub _ _ _ _ vu (limit_mul _ _ _ _ wL (limit_const K))
    have E : (fun t=>w t*V t-w t*K)=Y := by funext t;dsimp [Y];grind only
    rwa [E] at H
  have X0 t : X t≤0 := by
    have B := mul_le_mul_of_nonneg_left (cap t) (w0 t)
    dsimp [X]
    grind only
  have ER t : realAbs (X t-Y t)≤a t*(0-X t)+w t*b t := by
    have eq : X t-Y t=w t*(U t-V t) := by dsimp [X,Y];grind only
    rw [eq,site_abs_mul_nonnegative _ _ (w0 t)]
    have H := mul_le_mul_of_nonneg_left (err t) (w0 t)
    dsimp [X]
    grind only
  have wbL := limit_mul _ _ _ _ wL bL
  rw [AwgnFieldToolkit.mul_zero] at wbL
  have Lx := raw_score_limit_of_projected 0 (L-T*K) aL wbL a0 (fun t=>mul_nonneg (w0 t) (b0 t)) X0 Yl ER
  have L' := limit_neg _ _ Lx
  have E : (fun t=> -(X t))=(fun t=>w t*(K-U t)) := by funext t;dsimp [X];grind only
  rw [E,show -(L-T*K)=T*K-L by grind only] at L'
  exact L'

theorem relative_normalized_dot_deficit_limit {d : Nat}
    (U : Nat→R) (P Q : Nat→Fin d→R) (w z : Nat→R) (K W Z : R) (p q : Fin d→R)
    (E : RelativeScoreTail U (fun t=>dot (P t) (Q t)) K)
    (w0 : ∀ t,0≤w t) (z0 : ∀ t,0≤z t)
    (wL : RealConverges w W) (zL : RealConverges z Z)
    (pL : ∀ j,RealConverges (fun t=>w t*P t j) (p j))
    (qL : ∀ j,RealConverges (fun t=>z t*Q t j) (q j)) :
    RealConverges (fun t=>w t*z t*(K-U t)) ((W*Z)*K-dot p q) := by
  have V := limit_dot _ _ _ _ pL qL
  have Eq : (fun t=>dot (fun j=>w t*P t j) (fun j=>z t*Q t j))=
      (fun t=>(w t*z t)*dot (P t) (Q t)) := by
    funext t
    rw [dot_scale_left_real,dot_scale_right_real]
    grind only
  rw [Eq] at V
  exact relative_scaled_deficit_limit _ _ _ _ _ _ E
    (fun t=>mul_nonneg (w0 t) (z0 t)) (limit_mul _ _ _ _ wL zL) V

/-- In a kernel with one mixed and several singleton groups, only the
mixed-to-singleton scores need a projection-transfer proof. -/
theorem mixed_singleton_group_cross_deficits {d b : Nat}
    (U P : Nat→Fin d→R) (X : Nat→Fin b→Fin d→R)
    (w : Nat→R) (z : Nat→Fin b→R) (K W : R) (L : Fin b→R)
    (p : Fin d→R) (x : Fin b→Fin d→R)
    (w0 : ∀ t,0≤w t) (z0 : ∀ t i,0≤z t i)
    (wL : RealConverges w W) (zL : ∀ i,RealConverges (fun t=>z t i) (L i))
    (pL : ∀ j,RealConverges (fun t=>w t*P t j) (p j))
    (xL : ∀ i j,RealConverges (fun t=>z t i*X t i j) (x i j))
    (C : ∀ t i j,i≠j→dot (X t i) (X t j)≤K)
    (E : ∀ i,RelativeScoreTail (fun t=>dot (U t) (X t i)) (fun t=>dot (P t) (X t i)) K) :
    let Y : Nat→Fin (b+1)→Fin d→R := fun t=>Fin.cases (U t) (X t)
    let Z : Nat→Fin (b+1)→R := fun t=>Fin.cases (w t) (z t)
    let q : Fin (b+1)→Fin d→R := Fin.cases p x
    let k : Fin (b+1)→R := Fin.cases W L
    ∀ i j,i≠j→RealConverges (fun t=>Z t i*Z t j*(K-dot (Y t i) (Y t j))) (k i*k j*K-dot (q i) (q j)) := by
  intro Y Z q k i
  refine Fin.cases (fun j=>?_) (fun i j=>?_) i
  · refine Fin.cases (fun N=>False.elim (N rfl)) (fun j _=>?_) j
    exact relative_normalized_dot_deficit_limit _ _ _ _ _ _ _ _ _ _ (E j) w0 (fun t=>z0 t j)
      wL (zL j) pL (xL j)
  · refine Fin.cases (fun _=>?_) (fun j ne=>?_) j
    · have H := relative_normalized_dot_deficit_limit _ _ _ _ _ _ _ _ _ _ (E i) w0 (fun t=>z0 t i)
        wL (zL i) pL (xL i)
      have G : (fun t=>Z t i.succ*Z t 0*(K-dot (Y t i.succ) (Y t 0)))=
          (fun t=>w t*z t i*(K-dot (U t) (X t i))) := by
        funext t
        change z t i*w t*(K-dot (X t i) (U t))=_
        rw [dot_comm (X t i)]
        grind only
      have B : k i.succ*k 0*K-dot (q i.succ) (q 0)=W*L i*K-dot p (x i) := by
        change L i*W*K-dot (x i) p=_
        rw [dot_comm (x i)];grind only
      rwa [G,B]
    · have ne' : i≠j := fun z=>ne (congrArg Fin.succ z)
      have E' : RelativeScoreTail (fun t=>dot (X t i) (X t j)) (fun t=>dot (X t i) (X t j)) K := by
        refine ⟨fun t=>C t i j ne',fun _=>0,fun _=>0,fun _=>AwgnFieldToolkit.le_refl,
          fun _=>AwgnFieldToolkit.le_refl,limit_const 0,limit_const 0,fun t=>?_⟩
        have Z := show realAbs ((0:R))=0 by unfold realAbs;split <;> grind only
        rw [show dot (X t i) (X t j)-dot (X t i) (X t j)=0 by grind only,Z]
        grind only
      exact relative_normalized_dot_deficit_limit _ _ _ _ _ _ _ _ _ _ E' (fun t=>z0 t i) (fun t=>z0 t j)
        (zL i) (zL j) (xL i) (xL j)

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
