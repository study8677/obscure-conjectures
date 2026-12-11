import AWGNPhysicalOwnRows
import AWGNSingletonMixedPlanarSelection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm)

theorem own_rows_compact_profile_normal {n d : Nat}
    (U P : Nat→Fin d→R) (W Y : Nat→Fin n→Fin d→R)
    (u : Nat→Fin n→R) (w a b : Nat→R) (K L : R)
    (v : Fin d→R) (W0 Y0 : Fin n→Fin d→R) (u0 : Fin n→R)
    (own : Fin n→Prop)
    (wl : RealConverges w L) (wn : ∀ t,0≤w t) (al : RealConverges a 0) (bn : ∀ t,0≤b t)
    (vl : ∀ j,RealConverges (fun t=>w t*P t j) (v j))
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (own0 : ∀ t i,own i→dot (W t i) (P t)=0)
    (up : ∀ t i,¬own i→0<u t i)
    (ul : ∀ i,¬own i→RealConverges (fun t=>u t i) (u0 i))
    (bl : ∀ i,¬own i→RealConverges (fun t=>b t/u t i) 0)
    (YL : ∀ i,¬own i→∀ j,RealConverges (fun t=>u t i*Y t i j) (Y0 i j))
    (cap : ∀ t i,¬own i→dot (U t) (Y t i)≤K)
    (err : ∀ t i,¬own i→realAbs (dot (U t) (Y t i)-dot (P t) (Y t i))≤
       a t*(K-dot (U t) (Y t i)))
    (axis : ∀ t i,¬own i→realAbs (dot (W t i) (P t))≤b t*(K-dot (U t) (Y t i))) :
    ∀ i,dot (W0 i) v=0 := by
  classical
  intro i
  have H := limit_dot _ _ _ _ (WL i) vl
  have eq : (fun t=>dot (W t i) (fun j=>w t*P t j))=(fun t=>w t*dot (W t i) (P t)) := by
    funext t
    rw [dot_scale_right_real]
  rw [eq] at H
  by_cases m : own i
  · have T : (fun t=>w t*dot (W t i) (P t))=(fun _=>0) := by
      funext t
      rw [own0 t i m,AwgnFieldToolkit.mul_zero]
    rw [T] at H
    exact limit_unique _ _ _ H (limit_const 0)
  · have G := limit_dot _ _ _ _ vl (YL i m)
    have eq' : (fun t=>dot (fun j=>w t*P t j) (fun j=>u t i*Y t i j))=
        (fun t=>w t*u t i*dot (P t) (Y t i)) := by
      funext t
      rw [dot_scale_left_real,dot_scale_right_real]
      grind only
    rw [eq'] at G
    exact external_axis_compact_limit_zero (fun t=>dot (U t) (Y t i)) (fun t=>dot (P t) (Y t i))
      (fun t=>dot (W t i) (P t)) a b w (fun t=>u t i) K L (u0 i) (dot v (Y0 i)) (dot (W0 i) v)
      al wl (ul i m) (bl i m) wn bn (fun t=>up t i m) (fun t=>cap t i m)
      G H (fun t=>err t i m) (fun t=>axis t i m)

theorem compact_polar_from_relative_scores {d : Nat}
    (U P Y : Nat→Fin d→R) (w u a : Nat→R)
    (K L M : R) (v y : Fin d→R)
    (wl : RealConverges w L) (ul : RealConverges u M) (zero : L*M=0)
    (w0 : ∀ t,0≤w t) (u0 : ∀ t,0≤u t) (al : RealConverges a 0)
    (vL : ∀ j,RealConverges (fun t=>w t*P t j) (v j))
    (yL : ∀ j,RealConverges (fun t=>u t*Y t j) (y j))
    (cap : ∀ t,dot (U t) (Y t)≤K)
    (err : ∀ t,realAbs (dot (U t) (Y t)-dot (P t) (Y t))≤a t*(K-dot (U t) (Y t))) :
    dot v y≤0 := by
  have E := limit_mul _ _ _ _ wl ul
  rw [zero] at E
  have H := limit_dot _ _ _ _ vL yL
  have eq : (fun t=>dot (fun j=>w t*P t j) (fun j=>u t*Y t j))=
      (fun t=>(w t*u t)*dot (P t) (Y t)) := by
    funext t
    rw [dot_scale_left_real,dot_scale_right_real]
    grind only
  rw [eq] at H
  exact normalized_projected_score_nonpositive K _
    al (limit_const 0) (fun t=>AwgnFieldToolkit.mul_nonneg (w0 t) (u0 t)) E cap H
    (fun t=>by rw [AwgnFieldToolkit.add_zero];exact err t)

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
