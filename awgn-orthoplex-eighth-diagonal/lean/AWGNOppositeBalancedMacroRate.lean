import AWGNCanonicalInverseProfileTransfer
import AWGNMultiscaleDeficitLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm)

theorem bounded_weight_times_vanishing (a b : Nat→R)
    (a0 : ∀ t,0≤a t) (a1 : ∀ t,a t≤1) (bl : RealConverges b 0) :
    RealConverges (fun t=>a t*b t) 0 := by
  intro ε ep
  obtain ⟨N,H⟩ := bl ε ep
  refine ⟨N,fun t ht=>?_⟩
  have M : realAbs (b t)<ε := by
    have J := H t ht
    unfold realAbs
    split <;> grind only
  have N := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (a1 t) (realAbs_bounds (b t)).1
  have Z : realAbs (a t*b t)≤realAbs (b t) := by
    rw [site_abs_mul_nonnegative _ _ (a0 t)]
    grind only
  have N' := realAbs_bounds (a t*b t)
  constructor <;> grind only

/-- The balanced macro is little-o of each raw anchor when the two leading
normalized anchor profiles are exactly opposite. No rates or relative
scale between the anchors are assumed. -/
theorem opposite_balanced_macro_little_o {d : Nat}
    (X Y P E : Nat→Fin d→R) (w u a b : Nat→R)
    (v z e : Fin d→R) (c : R) (cp : 0<c)
    (opp : ∀ j,z j= -(c*v j))
    (pos : 0<dot e v)
    (vL : ∀ j,RealConverges (fun t=>w t*X t j) (v j))
    (zL : ∀ j,RealConverges (fun t=>u t*Y t j) (z j))
    (eL : ∀ j,RealConverges (fun t=>E t j) (e j))
    (a0 : ∀ t,0≤a t) (b0 : ∀ t,0≤b t) (mass : ∀ t,a t+b t=1)
    (Pdef : ∀ t j,P t j=a t*X t j+b t*Y t j)
    (Pbal : ∀ t,dot (E t) (P t)=0) :
    (∀ j,RealConverges (fun t=>w t*P t j) 0) ∧
    (∀ j,RealConverges (fun t=>u t*P t j) 0) := by
  let h := fun t=>dot (E t) (X t)
  let g := fun t=>dot (E t) (Y t)
  let l := dot e v
  let r := dot e z
  have zr : r= -(c*l) := by
    have J : z=(fun j=>(-c)*v j) := by funext j;rw [opp];grind only
    dsimp [r,l]
    rw [J,dot_scale_right_real]
    grind only
  have lp : 0<l := pos
  have rp : 0< -r := by
    have J := AwgnFieldToolkit.mul_pos cp lp
    grind only
  have hl : RealConverges (fun t=>w t*h t) l := by
    have J := limit_dot _ _ _ _ eL vL
    have eq : (fun t=>dot (E t) (fun j=>w t*X t j))=(fun t=>w t*h t) := by
      funext t
      unfold h
      rw [dot_scale_right_real]
    rwa [eq] at J
  have gl : RealConverges (fun t=>u t*g t) r := by
    have J := limit_dot _ _ _ _ eL zL
    have eq : (fun t=>dot (E t) (fun j=>u t*Y t j))=(fun t=>u t*g t) := by
      funext t
      unfold g
      rw [dot_scale_right_real]
    rwa [eq] at J
  have eq t : a t*h t+b t*g t=0 := by
    have J := Pbal t
    rw [show P t=(fun j=>a t*X t j+b t*Y t j) from funext (Pdef t),
      AwgnFieldProjection.dot_add_right,dot_scale_right_real,dot_scale_right_real] at J
    exact J
  let δ := fun t j=>(u t*g t)*(w t*X t j)-(w t*h t)*(u t*Y t j)
  have dl j : RealConverges (fun t=>δ t j) 0 := by
    have H := limit_sub _ _ _ _ (limit_mul _ _ _ _ gl (vL j)) (limit_mul _ _ _ _ hl (zL j))
    have Z : r*v j-l*z j=0 := by rw [opp,zr];grind only
    rwa [Z] at H
  have a1 t : a t≤1 := by have H:=mass t;have Z:=b0 t;grind only
  have b1 t : b t≤1 := by have H:=mass t;have Z:=a0 t;grind only
  have Eg t j : (-(u t*g t))*(w t*P t j)= -(a t*δ t j) := by
    dsimp [δ]
    rw [Pdef]
    have Q := eq t
    have V := congrArg (fun x:R=>x*(w t*u t*Y t j)) Q
    grind only
  have Eh t j : (w t*h t)*(u t*P t j)= -(b t*δ t j) := by
    dsimp [δ]
    rw [Pdef]
    have Q := eq t
    have V := congrArg (fun x:R=>x*(w t*u t*X t j)) Q
    grind only
  constructor
  · intro j
    have Z := limit_neg _ _ (bounded_weight_times_vanishing a (fun t=>δ t j) a0 a1 (dl j))
    rw [show -(0:R)=0 by grind only] at Z
    have T : (fun t=>-(a t*δ t j))=(fun t=>(-(u t*g t))*(w t*P t j)) :=
      funext (fun t=>(Eg t j).symm)
    rw [T] at Z
    have H := recovery_limit_when_weight_positive _ _ (-r) 0 rp (limit_neg _ _ gl) Z
    rwa [show (0:R)/(-r)=0 by grind only] at H
  · intro j
    have Z := limit_neg _ _ (bounded_weight_times_vanishing b (fun t=>δ t j) b0 b1 (dl j))
    rw [show -(0:R)=0 by grind only] at Z
    have T : (fun t=>-(b t*δ t j))=(fun t=>(w t*h t)*(u t*P t j)) :=
      funext (fun t=>(Eh t j).symm)
    rw [T] at Z
    have H := recovery_limit_when_weight_positive _ _ l 0 lp hl Z
    rwa [show (0:R)/l=0 by grind only] at H


/-- If two inverse scales see the same scalar with one nonzero and one
zero limiting value, the latter inverse scale is little-o of the former. -/
theorem vanishing_to_nonzero_scale_ratio (x a w : Nat→R) (v : R)
    (vn : v≠0) (wp : ∀ t,0<w t)
    (la : RealConverges (fun t=>a t*x t) 0)
    (lw : RealConverges (fun t=>w t*x t) v) :
    RealConverges (fun t=>a t/w t) 0 := by
  have T : (fun t=>(w t*x t)*(a t/w t))=(fun t=>a t*x t) := by
    funext t
    have E : (a t/w t)*w t=a t := AwgnFieldToolkit.div_mul_cancel (by have H:=wp t;grind only)
    grind only
  by_cases V : 0<v
  · have A : RealConverges (fun t=>(w t*x t)*(a t/w t)) 0 := by rwa [T]
    have B := recovery_limit_when_weight_positive _ _ v 0 V lw A
    rwa [show (0:R)/v=0 by grind only] at B
  · have P : 0< -v := by grind only
    have L := limit_neg _ _ la
    rw [show -(0:R)=0 by grind only] at L
    have Q : (fun t=>-(a t*x t))=(fun t=>(-(w t*x t))*(a t/w t)) := by
      funext t
      have H:=congrFun T t
      grind only
    rw [Q] at L
    have B := recovery_limit_when_weight_positive _ _ (-v) 0 P (limit_neg _ _ lw) L
    rwa [show (0:R)/(-v)=0 by grind only] at B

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
