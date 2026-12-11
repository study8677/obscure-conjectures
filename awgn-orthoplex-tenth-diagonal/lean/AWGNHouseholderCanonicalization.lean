import AWGNRotatedNormalFrame
import AWGNUpperCodeGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec dot_comm dot_sub)

structure FixedOrthogonalMap (d : Nat) where
  run : (Fin d→R)→Fin d→R
  dot_preserve : ∀ x y,dot (run x) (run y)=dot x y
  mix_preserve : ∀ x y a b,run (vectorMix x y a b)=vectorMix (run x) (run y) a b
  preserves_limits : ∀ (x : Nat→Fin d→R) (u : Fin d→R),
      (∀ j,RealConverges (fun t=>x t j) (u j))→
      ∀ j,RealConverges (fun t=>run (x t) j) (run u j)

def FixedOrthogonalMap.identity (d : Nat) : FixedOrthogonalMap d :=
  ⟨id,fun _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ h=>h⟩

def FixedOrthogonalMap.compose {d : Nat} (f g : FixedOrthogonalMap d) : FixedOrthogonalMap d :=
  ⟨fun x=>f.run (g.run x),fun x y=>(f.dot_preserve _ _).trans (g.dot_preserve x y),
    fun x y a b=>by rw [g.mix_preserve,f.mix_preserve],
    fun x u h=>f.preserves_limits _ _ (g.preserves_limits x u h)⟩

noncomputable def householder {d : Nat} (z x : Fin d→R) : Fin d→R :=
  vectorMix x z 1 (-(2*dot x z/dot z z))

theorem householder_dot_preserve {d : Nat} (z : Fin d→R)
    (h : dot z z≠0) (x y : Fin d→R) :
    dot (householder z x) (householder z y)=dot x y := by
  let c := -(2*dot x z/dot z z)
  let e := -(2*dot y z/dot z z)
  have C : c*dot z z= -(2*dot x z) := by
    have H := AwgnFieldToolkit.div_mul_cancel (a:=2*dot x z) h
    dsimp [c]
    grind
  have E : e*dot z z= -(2*dot y z) := by
    have H := AwgnFieldToolkit.div_mul_cancel (a:=2*dot y z) h
    dsimp [e]
    grind
  change dot (vectorMix x z 1 c) (vectorMix y z 1 e)=dot x y
  rw [vector_mix_dot,dot_comm z y]
  have J : (c*e)*dot z z= -(c*(2*dot y z)) := by grind
  have K : (c*e)*dot z z= -(e*(2*dot x z)) := by grind
  grind

theorem householder_mix_preserve {d : Nat} (z x y : Fin d→R) (a b : R) :
    householder z (vectorMix x y a b)=vectorMix (householder z x) (householder z y) a b := by
  have dotlin : dot (vectorMix x y a b) z=a*dot x z+b*dot y z := by
    rw [dot_comm _ z]
    unfold vectorMix
    rw [AwgnFieldProjection.dot_add_right,dot_scale_right_real,dot_scale_right_real,dot_comm z x,dot_comm z y]
  funext j
  unfold householder
  rw [dotlin]
  dsimp [vectorMix]
  grind

theorem householder_limit {d : Nat} (z : Fin d→R) (x : Nat→Fin d→R) (u : Fin d→R)
    (h : ∀ j,RealConverges (fun t=>x t j) (u j)) :
    ∀ j,RealConverges (fun t=>householder z (x t) j) (householder z u j) := by
  intro j
  have P := limit_dot _ _ _ _ h (fun j=>limit_const (z j))
  have Q := limit_mul _ _ _ _ (limit_const (-(2/dot z z))) P
  have E : (fun t=> -(2/dot z z)*dot (x t) z)=(fun t=> -(2*dot (x t) z/dot z z)) := by
    funext t;grind
  rw [E,show -(2/dot z z)*dot u z= -(2*dot u z/dot z z) by grind] at Q
  exact limit_add _ _ _ _ (limit_mul _ _ _ _ (limit_const 1) (h j)) (limit_mul _ _ _ _ Q (limit_const (z j)))

noncomputable def householderMap {d : Nat} (z : Fin d→R) (h : dot z z≠0) : FixedOrthogonalMap d :=
  ⟨householder z,householder_dot_preserve z h,householder_mix_preserve z,householder_limit z⟩

theorem householder_fixes_orthogonal {d : Nat} (z x : Fin d→R) (h : dot x z=0) :
    householder z x=x := by
  funext j
  unfold householder vectorMix
  rw [h]
  grind

theorem householder_maps_equal_norms {d : Nat} (x y : Fin d→R) (h : dot x x=dot y y) (ne : x≠y) :
    let z := fun j=>x j-y j
    dot z z≠0 ∧ householder z x=y := by
  intro z
  have Z : dot z z≠0 := by
    intro H
    apply ne
    funext j
    have E := AwgnFieldProjection.dot_self_eq_zero z H j
    change x j-y j=0 at E
    grind
  have two : dot z z=2*dot x z := by
    change dot (fun j=>x j-y j) (fun j=>x j-y j)=2*dot x (fun j=>x j-y j)
    rw [dot_sub,dot_sub,dot_comm (fun j=>x j-y j) x,dot_comm (fun j=>x j-y j) y,dot_sub,dot_sub,dot_comm y x]
    grind
  have E : 2*dot x z/dot z z=1 := by
    have G := AwgnFieldToolkit.div_mul_cancel (a:=2*dot x z) Z
    grind
  refine ⟨Z,?_⟩
  funext j
  unfold householder vectorMix
  rw [E]
  change (1:R)*x j+(-1)*(x j-y j)=y j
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
