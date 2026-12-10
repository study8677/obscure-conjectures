import AWGNSharedDifferenceNormalizer
import AWGNSecondExteriorPolarLine

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

set_option maxHeartbeats 1300000 in
/-- Two-stage cancellation removes the entire old normalized scale of
the unnormalized second macro. Crucially it need not bound the second
macro itself, nor compare the former two exterior rates. -/
theorem exact_second_balance_drops_old_scale {d : Nat}
    (A : Nat→Fin 2→Fin d→R) (B E : Nat→Fin d→R) (α θ u : Nat→Fin 2→R)
    (r w b : Nat→R) (e q : Fin d→R) (c cA : R)
    (_rP : ∀ t,0<r t) (_wP : ∀ t,0<w t) (bP : ∀ t,0<b t) (uP : ∀ t i,0<u t i)
    (_cp : 0<c) (ca : 0<cA) (ep : 0<dot e e) (_eq : dot e q=0)
    (EL : ∀ j,RealConverges (fun t=>E t j) (e j))
    (AL : ∀ j,RealConverges (fun t=>u t 0*A t 0 j) (e j))
    (A1 : ∀ j,RealConverges (fun t=>u t 1*A t 1 j) (-(cA*e j)))
    (BL : ∀ j,RealConverges (fun t=>b t*B t j) (q j))
    (Pold : ∀ j,RealConverges (fun t=>w t*(α t 0*A t 0 j+α t 1*A t 1 j)) (-(c*q j)))
    (rate : RealConverges (fun t=>w t*r t/b t) c)
    (mass : ∀ t,θ t 0+θ t 1=α t 0+α t 1)
    (ex : ∀ t,dot (E t) (fun j=>θ t 0*A t 0 j+θ t 1*A t 1 j+r t*B t j)=0) :
    ∀ j,RealConverges (fun t=>w t*(θ t 0*A t 0 j+θ t 1*A t 1 j+r t*B t j)) 0 := by
  let h := fun t=>dot (E t) (A t 0)
  let k := fun t=>dot (E t) (A t 1)
  let D := fun t=>h t-k t
  let v := dot e e
  let testDot (X : Nat→Fin d→R) (u : Nat→R) (h : Fin d→R)
      (H : ∀ j,RealConverges (fun t=>u t*X t j) (h j)) :
      RealConverges (fun t=>u t*dot (E t) (X t)) (dot e h) := by
    have L := limit_dot _ _ _ _ EL H
    have J : (fun t=>dot (E t) (fun j=>u t*X t j))=(fun t=>u t*dot (E t) (X t)) := by
      funext t;rw [dot_scale_right_real]
    rwa [J] at L
  have hL : RealConverges (fun t=>u t 0*h t) v := testDot _ _ _ AL
  have kL : RealConverges (fun t=>u t 1*k t) (-(cA*v)) := by
    have H := testDot _ _ _ A1
    have E : (fun j=> -(cA*e j))=(fun j=>(-cA)*e j) := by funext j;grind only
    rw [E,dot_scale_right_real] at H
    dsimp [v]
    grind only
  have pos : -(cA*v)<0 := by have P:=AwgnFieldToolkit.mul_pos ca ep;dsimp [v];grind only
  let a := fun j=>e j/v
  have av j : a j*v=e j := AwgnFieldToolkit.div_mul_cancel (by have T:=ep;dsimp [v];grind only)
  let g := fun t j=>A t 0 j-a j*h t
  let l := fun t j=>A t 1 j-a j*k t
  have g0 j : RealConverges (fun t=>u t 0*g t j) 0 := by
    have T := limit_sub _ _ _ _ (AL j) (limit_mul _ _ _ _ (limit_const (a j)) hL)
    rw [av,show e j-e j=0 by grind only] at T
    have Eq : (fun t=>u t 0*A t 0 j-a j*(u t 0*h t))=(fun t=>u t 0*g t j) := by funext t;dsimp [g];grind only
    rwa [Eq] at T
  have l0 j : RealConverges (fun t=>u t 1*l t j) 0 := by
    have T := limit_sub _ _ _ _ (A1 j) (limit_mul _ _ _ _ (limit_const (a j)) kL)
    have Z : -(cA*e j)-a j*-(cA*v)=0 := by have M:=av j;grind only
    rw [Z] at T
    have Eq : (fun t=>u t 1*A t 1 j-a j*(u t 1*k t))=(fun t=>u t 1*l t j) := by funext t;dsimp [l];grind only
    rwa [Eq] at T
  obtain ⟨η,ηp,dL,diffL⟩ := shared_difference_normalizer h k (fun t=>u t 0) (fun t=>u t 1)
    g l v (-(cA*v)) ep pos (fun t=>uP t 0) (fun t=>uP t 1) hL kL g0 l0
  have nL j : RealConverges (fun t=>η t*(A t 0 j-A t 1 j)) (a j) := by
    have M := limit_add _ _ _ _ (diffL j) (limit_mul _ _ _ _ (limit_const (a j)) dL)
    rw [Lean.Grind.Semiring.mul_one,AwgnFieldToolkit.zero_add] at M
    have Eq : (fun t=>η t*(g t j-l t j)+a j*(η t*(h t-k t)))=
        (fun t=>η t*(A t 0 j-A t 1 j)) := by funext t;dsimp [g,l];grind only
    rwa [Eq] at M
  have ratioL j : RealConverges (fun t=>(A t 0 j-A t 1 j)/D t) (a j) := by
    obtain ⟨N,H⟩ := limit_strict_positive_eventually dL (show (0:R)<1 by grind only)
    have NZ : ∃ N,∀ t,N≤t→D t≠0 := ⟨N,fun t nt=>by
      intro E
      have T := H t nt
      change 0<η t*D t at T
      rw [E,AwgnFieldToolkit.mul_zero] at T
      grind only⟩
    have L := stable_ratio_from_scaled_limits (fun t=>A t 0 j-A t 1 j) D η _ _ (show (0:R)<1 by grind only) (nL j) dL NZ
    rwa [show a j/1=a j by grind only] at L
  have rBL j : RealConverges (fun t=>w t*r t*B t j) (c*q j) := by
    have L := limit_mul _ _ _ _ rate (BL j)
    have Eq : (fun t=>w t*r t/b t*(b t*B t j))=(fun t=>w t*r t*B t j) := by
      funext t
      have I : (w t*r t/b t)*b t=w t*r t := AwgnFieldToolkit.div_mul_cancel (by have H:=bP t;grind only)
      grind only
    rwa [Eq] at L
  let U := fun t j=>α t 0*A t 0 j+α t 1*A t 1 j+r t*B t j
  have UL j : RealConverges (fun t=>w t*U t j) 0 := by
    have L := limit_add _ _ _ _ (Pold j) (rBL j)
    have E : (fun t=>w t*(α t 0*A t 0 j+α t 1*A t 1 j)+w t*r t*B t j)=(fun t=>w t*U t j) := by
      funext t;dsimp [U];grind only
    rw [E,show -(c*q j)+c*q j=0 by grind only] at L
    exact L
  have HL : RealConverges (fun t=>w t*dot (E t) (U t)) 0 := by
    have Q := testDot U w (fun _=>0) UL
    rwa [AwgnFieldProjection.dot_zero_right] at Q
  let δ := fun t=>θ t 0-α t 0
  have corr : RealConverges (fun t=>w t*δ t*D t) 0 := by
    have E : (fun t=> -(w t*dot (E t) (U t)))=(fun t=>w t*δ t*D t) := by
      funext t
      have I : (fun j=>θ t 0*A t 0 j+θ t 1*A t 1 j+r t*B t j)=
          (fun j=>U t j+δ t*(A t 0 j-A t 1 j)) := by
        funext j;have H:=mass t;dsimp [U,δ];grind only
      have zero := ex t
      rw [I,AwgnFieldProjection.dot_add_right,dot_scale_right_real,AwgnFieldProjection.dot_sub] at zero
      dsimp [D,h,k]
      grind only
    have H := limit_neg _ _ HL
    rw [E,show -(0:R)=0 by grind only] at H
    exact H
  intro j
  have M := limit_mul _ _ _ _ corr (ratioL j)
  rw [AwgnFieldToolkit.zero_mul] at M
  obtain ⟨N,H⟩ := limit_strict_positive_eventually dL (show (0:R)<1 by grind only)
  have L := limit_add _ _ _ _ (UL j) M
  rw [AwgnFieldToolkit.zero_add] at L
  apply limit_congr_eventually_equal _ _ _ L
  refine ⟨N,fun t nt=>?_⟩
  have DD : D t≠0 := by
    intro E;have Q:=H t nt;change 0<η t*D t at Q;rw [E,AwgnFieldToolkit.mul_zero] at Q;grind only
  have E : ((A t 0 j-A t 1 j)/D t)*D t=A t 0 j-A t 1 j := AwgnFieldToolkit.div_mul_cancel DD
  have Z := mass t
  dsimp [U,δ]
  grind only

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
