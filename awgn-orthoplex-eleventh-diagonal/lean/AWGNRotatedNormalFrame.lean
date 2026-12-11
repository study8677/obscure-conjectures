import AWGNNormalFrameLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_add_right dot_comm basisVec)

def vectorMix {d : Nat} (X Y : Fin d→R) (p q : R) : Fin d→R :=
  fun j=>p*X j+q*Y j

theorem vector_mix_dot {d : Nat} (X Y Z W : Fin d→R) (p q u v : R) :
    dot (vectorMix X Y p q) (vectorMix Z W u v)=
      p*u*dot X Z+p*v*dot X W+q*u*dot Y Z+q*v*dot Y W := by
  have dist (A B C : Fin d→R) (a b : R) :
      dot A (vectorMix B C a b)=a*dot A B+b*dot A C := by
    unfold vectorMix
    rw [dot_add_right,dot_scale_right_real,dot_scale_right_real]
  rw [dist,dot_comm (vectorMix X Y p q) Z,dot_comm (vectorMix X Y p q) W,dist,dist]
  rw [dot_comm Z X,dot_comm Z Y,dot_comm W X,dot_comm W Y]
  grind

def normalRotateE {d : Nat} (X Y : Fin d→R) (p q : R) : Fin d→R :=
  vectorMix X Y p q

noncomputable def normalRotateF {d : Nat} (X Y : Fin d→R) (p q : R) : Fin d→R :=
  vectorMix X Y (-q*dot Y Y) (p*dot X X)

theorem rotated_frame_orthogonal {d : Nat} (X Y : Fin d→R) (p q : R)
    (h : dot X Y=0) : dot (normalRotateE X Y p q) (normalRotateF X Y p q)=0 := by
  unfold normalRotateE normalRotateF
  rw [vector_mix_dot,h,dot_comm Y X,h]
  grind

theorem normal_rotate_e_limit {d : Nat} (X Y : Nat→Fin d→R)
    (x y : Fin d→R) (p q : R)
    (hx : ∀ j,RealConverges (fun t=>X t j) (x j))
    (hy : ∀ j,RealConverges (fun t=>Y t j) (y j)) :
    ∀ j,RealConverges (fun t=>normalRotateE (X t) (Y t) p q j) (vectorMix x y p q j) :=
  fun j=>limit_add _ _ _ _ (limit_mul _ _ _ _ (limit_const p) (hx j))
    (limit_mul _ _ _ _ (limit_const q) (hy j))

theorem normal_rotate_f_limit {d : Nat} (X Y : Nat→Fin d→R)
    (x y : Fin d→R) (p q : R)
    (hx : ∀ j,RealConverges (fun t=>X t j) (x j))
    (hy : ∀ j,RealConverges (fun t=>Y t j) (y j))
    (ex : dot x x=1) (ey : dot y y=1) :
    ∀ j,RealConverges (fun t=>normalRotateF (X t) (Y t) p q j) (vectorMix x y (-q) p j) := by
  intro j
  have hXX := limit_dot _ _ _ _ hx hx
  have hYY := limit_dot _ _ _ _ hy hy
  rw [ex] at hXX
  rw [ey] at hYY
  have H := limit_add _ _ _ _
    (limit_mul _ _ _ _ (limit_mul _ _ _ _ (limit_const (-q)) hYY) (hx j))
    (limit_mul _ _ _ _ (limit_mul _ _ _ _ (limit_const p) hXX) (hy j))
  simpa only [vectorMix,normalRotateF,Lean.Grind.Semiring.mul_one] using H

/-- Metric-weighted rotation preserves exact orthogonality; no unit-vector
normalization is necessary. Every normal vector orthogonal to E is a
multiple of F, and vice versa. -/
theorem rotated_frame_normal_lines {m : Nat} (V : Fin m→Fin (m+2)→R)
    (h : TrivialKernel (normalHead V)) (p q : R) (hn : p≠0 ∨ q≠0)
    (z : Fin (m+2)→R) (hz : ∀ i,dot (V i) z=0) :
    let X := normalGraphX V h
    let Y := normalGraphY V h
    let E := normalRotateE X Y p q
    let F := normalRotateF X Y p q
    (dot z E=0→∃ b:R,z=(fun j=>b*F j)) ∧
    (dot z F=0→∃ a:R,z=(fun j=>a*E j)) := by
  intro X Y E F
  let η := normalTail z 1
  let ξ := normalTail z 0+η*normalGraphSlope V h
  have re : z=vectorMix X Y ξ η := normal_graph_frame_representation V h z hz
  have B := normal_graph_frame V h
  change (∀ i,dot (V i) X=0) ∧ (∀ i,dot (V i) Y=0) ∧ 0<dot X X ∧ 0<dot Y Y ∧ dot X Y=0 at B
  obtain ⟨_,_,xpos,ypos,orth⟩ := B
  have orth' := (dot_comm Y X).trans orth
  have er : dot z E=ξ*p*dot X X+η*q*dot Y Y := by
    rw [re]
    change dot (vectorMix X Y ξ η) (vectorMix X Y p q)=_
    rw [vector_mix_dot,orth,orth']
    grind
  have fr : dot z F=(dot X X*dot Y Y)*(-ξ*q+η*p) := by
    rw [re]
    change dot (vectorMix X Y ξ η) (vectorMix X Y (-q*dot Y Y) (p*dot X X))=_
    rw [vector_mix_dot,orth,orth']
    grind
  constructor
  · intro ez
    rw [er] at ez
    by_cases P : p=0
    · have Q : q≠0 := hn.resolve_left (fun K=>K P)
      let b := ξ/(-q*dot Y Y)
      have U : b*(-q*dot Y Y)=ξ := AwgnFieldToolkit.div_mul_cancel (by grind)
      have Vv : η=0 := by grind
      refine ⟨b,?_⟩
      funext j
      rw [re]
      change ξ*X j+η*Y j=b*((-q*dot Y Y)*X j+(p*dot X X)*Y j)
      grind
    · let b := η/(p*dot X X)
      have U : b*(p*dot X X)=η := AwgnFieldToolkit.div_mul_cancel (by grind)
      have L : (ξ-b*(-q*dot Y Y))*(p*dot X X)=0 := by grind
      have H : ξ=b*(-q*dot Y Y) := by grind
      refine ⟨b,?_⟩
      funext j
      rw [re]
      change ξ*X j+η*Y j=b*((-q*dot Y Y)*X j+(p*dot X X)*Y j)
      grind
  · intro fz
    rw [fr] at fz
    have B := AwgnFieldToolkit.mul_pos xpos ypos
    have J : -ξ*q+η*p=0 := by grind
    by_cases P : p=0
    · have Q : q≠0 := hn.resolve_left (fun K=>K P)
      let a := η/q
      have U : a*q=η := AwgnFieldToolkit.div_mul_cancel Q
      have H : ξ=0 := by grind
      refine ⟨a,?_⟩
      funext j
      rw [re]
      change ξ*X j+η*Y j=a*(p*X j+q*Y j)
      grind
    · let a := ξ/p
      have U : a*p=ξ := AwgnFieldToolkit.div_mul_cancel P
      have S : (η-a*q)*p=0 := by grind
      have H : η=a*q := by grind
      refine ⟨a,?_⟩
      funext j
      rw [re]
      change ξ*X j+η*Y j=a*(p*X j+q*Y j)
      grind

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
