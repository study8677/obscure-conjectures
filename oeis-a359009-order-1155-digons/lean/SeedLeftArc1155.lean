import SeedMarkNumeric1155
import CircleGridOppositeSigns

namespace N1155
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

noncomputable def markLinear1155 (b : R) (m z : Point R) : R :=
  m.y*(b-z.x)+(m.x-b)*z.y

noncomputable def markAntipode1155 (b : R) (m : Point R) : Point R := ⟨2*b-m.x,-m.y⟩

theorem markLinear_cont1155 (b : R) (m : Point R) : ScalarContinuous (markLinear1155 b m) := by
  intro x z c
  exact limit_add _ _ _ _
    (limit_mul _ _ _ _ (limit_const _) (limit_sub _ _ _ _ (limit_const _) c.1))
    (limit_mul _ _ _ _ (limit_const _) c.2)

theorem markLinear_positive_corner1155 (b R0 : R) (Rpos : 0<R0)
    (m z : Point R) (my : 0<m.y)
    (m0 : (m.x-b)*(m.x-b)+m.y*m.y=R0) (z0 : (z.x-b)*(z.x-b)+z.y*z.y=R0)
    (hp : m.x-b<b-z.x) (hn : -(b-z.x)<m.x-b) :
    0<markLinear1155 b m z := by
  let U := m.x-b
  let T := b-z.x
  have tp : 0<T := by dsimp [T,U];grind only
  have tc : 0<T*T-U*U := by
    have a := mul_pos (show 0<T-U by dsimp [T,U];grind only) (show 0<T+U by dsimp [T,U];grind only)
    grind only
  have mb : T*T+z.y*z.y=R0 := by dsimp [T];grind only
  have ma : U*U+m.y*m.y=R0 := m0
  have P := mul_pos Rpos tc
  have eq : (m.y*T)*(m.y*T)-(U*z.y)*(U*z.y)=R0*(T*T-U*U) := by
    have a := congrArg (fun q : R=>T*T*q) ma
    have b := congrArg (fun q : R=>U*U*q) mb
    grind only
  have pn := mul_pos my tp
  change 0<m.y*T+U*z.y
  by_cases lt : 0<m.y*T+U*z.y
  · exact lt
  · have z := mul_nonneg (show 0≤ -(m.y*T+U*z.y) by grind only)
      (show 0≤m.y*T-U*z.y by grind only)
    grind only

theorem marked_circle_forces_left1155 (b R0 : R) (Rpos : 0<R0) (m : Point R) (my : 0<m.y)
    (m0 : (m.x-b)*(m.x-b)+m.y*m.y=R0)
    (E : PlaneSet) (con : Connected E)
    (on : ∀ z,E z→(z.x-b)*(z.x-b)+z.y*z.y=R0)
    (avoid : ∀ z,E z→z≠m∧z≠markAntipode1155 b m)
    (p q : Point R) (cp : BoxClosure E p) (cq : BoxClosure E q) (py : p.y<0) (qy : 0<q.y)
    (pos : 0<markLinear1155 b m p) :
    ∃ z,E z ∧ z.y=0 ∧ z.x<b := by
  let A : Carrier := ⟨⟨b,0⟩,R0,Rpos⟩
  let u := markAntipode1155 b m
  have n (z : Point R) (hz : E z) : markLinear1155 b m z≠0 := by
    intro h
    have mu : m≠u := by
      intro e
      have y := congrArg Point.y e
      change m.y= -m.y at y
      grind only
    have am : A.has m := by
      change (m.x-b)*(m.x-b)+(m.y-0)*(m.y-0)-R0=0
      grind only
    have au : A.has u := by
      change (2*b-m.x-b)*(2*b-m.x-b)+(-m.y-0)*(-m.y-0)-R0=0
      grind only
    have az : A.has z := by
      have H := on z hz
      change (z.x-b)*(z.x-b)+(z.y-0)*(z.y-0)-R0=0
      grind only
    have E : chordLineSide m u z = -2*markLinear1155 b m z := by
      simp only [chordLineSide,Point.cross,Point.sub,u,markAntipode1155,markLinear1155]
      grind only
    have hz0 : chordLineSide m u z=0 := by rw [E,h];grind only
    exact (carrier_line_only_two A m u z mu am au az hz0).elim (avoid z hz).1 (avoid z hz).2
  obtain ⟨x,xE,xp⟩ := closure_scalar_sign_reached E _ (markLinear_cont1155 b m) p cp pos
  obtain ⟨z,zE,zy⟩ := scalar_opposite_signs_force_zero_connected_closure E Point.y
    (fun _ _ c=>c.2) con p q cp cq py qy
  have Z := connected_pos_rigid E _ con (markLinear_cont1155 b m) n x z xE zE xp
  refine ⟨z,zE,zy,?_⟩
  unfold markLinear1155 at Z
  rw [zy] at Z
  by_cases s : z.x<b
  · exact s
  · have z0 := mul_nonneg (show 0≤m.y by grind only) (show 0≤z.x-b by grind only)
    grind only

#print axioms marked_circle_forces_left1155
end N1155
