import AWGNPreparedTwoBlockRelativeScore
import AWGNThreeGuardOneFreeRay

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)
open AwgnFieldToolkit (le_of_lt)

theorem negative_common_ray_dot_nonnegative {d : Nat} (g x y : Fin d→R)
    (a b : R) (a0 : 0≤a) (b0 : 0≤b) (g0 : 0≤dot g g)
    (ex : ∀ j,x j= -(a*g j)) (ey : ∀ j,y j= -(b*g j)) : 0≤dot x y := by
  have X : x=(fun j=> (-a)*g j) := funext (fun j=>by rw [ex];grind only)
  have Y : y=(fun j=> (-b)*g j) := funext (fun j=>by rw [ey];grind only)
  rw [X,Y,dot_scale_left_real,dot_scale_right_real]
  have E : (-a)*((-b)*dot g g)=a*(b*dot g g) := by grind only
  rw [E]
  exact AwgnFieldToolkit.mul_nonneg a0 (AwgnFieldToolkit.mul_nonneg b0 g0)

theorem negative_common_ray_dot_positive {d : Nat} (g x y : Fin d→R)
    (a b : R) (a0 : 0<a) (b0 : 0<b) (g0 : 0<dot g g)
    (ex : ∀ j,x j= -(a*g j)) (ey : ∀ j,y j= -(b*g j)) : 0<dot x y := by
  have X : x=(fun j=> (-a)*g j) := funext (fun j=>by rw [ex];grind only)
  have Y : y=(fun j=> (-b)*g j) := funext (fun j=>by rw [ey];grind only)
  rw [X,Y,dot_scale_left_real,dot_scale_right_real]
  have E : (-a)*((-b)*dot g g)=a*(b*dot g g) := by grind only
  rw [E]
  exact AwgnFieldToolkit.mul_pos a0 (AwgnFieldToolkit.mul_pos b0 g0)

theorem same_ray_compact_lanes_not_both_divergent {d : Nat}
    (g x y : Fin d→R) (sp : 0<dot g g)
    (a b : R) (a0 : 0≤a) (b0 : 0≤b)
    (xe : ∀ j,x j= -(a*g j)) (ye : ∀ j,y j= -(b*g j))
    (P Q : Nat→Fin d→R) (p q raw : Nat→R) (K A B : R)
    (p0 : ∀ t,0≤p t) (q0 : ∀ t,0≤q t)
    (A0 : 0≤A) (B0 : 0≤B)
    (pl : RealConverges p A) (ql : RealConverges q B)
    (xl : ∀ j,RealConverges (fun t=>p t*P t j) (x j))
    (yl : ∀ j,RealConverges (fun t=>q t*Q t j) (y j))
    (xm : A+coordSize x=1) (ym : B+coordSize y=1)
    (rel : RelativeScoreTail raw (fun t=>dot (P t) (Q t)) K) : 0<A ∨ 0<B := by
  by_cases Z : 0<A
  · exact Or.inl Z
  · right
    by_cases T : 0<B
    · exact T
    · exfalso
      have Az : A=0 := by grind only
      have Bz : B=0 := by grind only
      have z : coordSize (fun _ : Fin d=>(0:R))=0 := by simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero]
      have ap : 0<a := by
        by_cases ap : 0<a
        · exact ap
        · have az : a=0 := by grind only
          have xz : x=(fun _=>0) := funext (fun j=>by rw [xe,az];grind only)
          rw [xz,z,Az] at xm
          grind only
      have bp : 0<b := by
        by_cases bp : 0<b
        · exact bp
        · have bz : b=0 := by grind only
          have yz : y=(fun _=>0) := funext (fun j=>by rw [ye,bz];grind only)
          rw [yz,z,Bz] at ym
          grind only
      have H := normalized_relative_pair_score_nonpositive raw P Q p q K A B x y rel p0 q0 pl ql
        (by rw [Az,AwgnFieldToolkit.zero_mul]) xl yl
      have G := negative_common_ray_dot_positive g x y a b ap bp sp xe ye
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
