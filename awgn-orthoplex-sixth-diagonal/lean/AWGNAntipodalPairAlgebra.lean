import AWGNFourthDiagonalStructure

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_add_right dot_comm dot_sub)

noncomputable def pairCenter {d : Nat} (x y : Fin d→R) : Fin d→R :=
  fun j=>(1/2:R)*(x j+y j)

noncomputable def pairAxis {d : Nat} (x y : Fin d→R) : Fin d→R :=
  fun j=>(1/2:R)*(x j-y j)

theorem paired_center_self_axis {d : Nat} (x y : Fin d→R)
    (h : dot x x=dot y y) : dot (pairCenter x y) (pairAxis x y)=0 := by
  unfold pairCenter pairAxis
  rw [dot_scale_left_real,dot_scale_right_real,dot_sub,
    dot_comm (fun j=>x j+y j) x,dot_add_right,
    dot_comm (fun j=>x j+y j) y,dot_add_right,dot_comm y x,h]
  grind

theorem paired_center_site_dot {d : Nat} (x y z : Fin d→R) :
    dot (pairCenter x y) z=(1/2:R)*(dot x z+dot y z) := by
  unfold pairCenter
  rw [dot_scale_left_real,dot_comm (fun j=>x j+y j) z,dot_add_right,dot_comm z x,dot_comm z y]

theorem scaled_paired_cross_terms {d : Nat} (x y u v : Fin d→R) (s : R) :
    let C := s*dot (pairCenter x y) (pairCenter u v)
    let A := s*dot (pairCenter x y) (pairAxis u v)
    let B := s*dot (pairAxis x y) (pairCenter u v)
    let D := s*dot (pairAxis x y) (pairAxis u v)
    s*dot x u=C+A+B+D ∧ s*dot x v=C-A+B-D ∧
      s*dot y u=C+A-B-D ∧ s*dot y v=C-A-B+D := by
  intro C A B D
  have H : ((1:R)/2)*(2:R)=1 := AwgnFieldToolkit.div_mul_cancel (by grind)
  have H₁ : (fun j=>pairCenter x y j+pairAxis x y j)=x := by
    funext j
    unfold pairCenter pairAxis
    grind
  have H₂ : (fun j=>pairCenter x y j-pairAxis x y j)=y := by
    funext j
    unfold pairCenter pairAxis
    grind
  have H₃ : (fun j=>pairCenter u v j+pairAxis u v j)=u := by
    funext j
    unfold pairCenter pairAxis
    grind
  have H₄ : (fun j=>pairCenter u v j-pairAxis u v j)=v := by
    funext j
    unfold pairCenter pairAxis
    grind
  dsimp only [C,A,B,D]
  constructor
  · rw [←H₁,←H₃,dot_add_right,dot_comm (fun j=>pairCenter x y j+pairAxis x y j),dot_add_right,
        dot_comm (fun j=>pairCenter x y j+pairAxis x y j),dot_add_right]
    rw [dot_comm (pairCenter u v) (pairCenter x y),dot_comm (pairCenter u v) (pairAxis x y),
        dot_comm (pairAxis u v) (pairCenter x y),dot_comm (pairAxis u v) (pairAxis x y)]
    grind
  constructor
  · rw [←H₁,←H₄,dot_sub,dot_comm (fun j=>pairCenter x y j+pairAxis x y j),dot_add_right,
        dot_comm (fun j=>pairCenter x y j+pairAxis x y j),dot_add_right]
    rw [dot_comm (pairCenter u v) (pairCenter x y),dot_comm (pairCenter u v) (pairAxis x y),
        dot_comm (pairAxis u v) (pairCenter x y),dot_comm (pairAxis u v) (pairAxis x y)]
    grind
  constructor
  · rw [←H₂,←H₃,dot_add_right,dot_comm (fun j=>pairCenter x y j-pairAxis x y j),dot_sub,
        dot_comm (fun j=>pairCenter x y j-pairAxis x y j),dot_sub]
    rw [dot_comm (pairCenter u v) (pairCenter x y),dot_comm (pairCenter u v) (pairAxis x y),
        dot_comm (pairAxis u v) (pairCenter x y),dot_comm (pairAxis u v) (pairAxis x y)]
    grind
  · rw [←H₂,←H₄,dot_sub,dot_comm (fun j=>pairCenter x y j-pairAxis x y j),dot_sub,
        dot_comm (fun j=>pairCenter x y j-pairAxis x y j),dot_sub]
    rw [dot_comm (pairCenter u v) (pairCenter x y),dot_comm (pairCenter u v) (pairAxis x y),
        dot_comm (pairAxis u v) (pairCenter x y),dot_comm (pairAxis u v) (pairAxis x y)]
    grind

theorem sharp_center_axis_and_axis_axis_cap {d : Nat} (x y u v : Fin d→R) (s K : R)
    (h₁ : s*dot x u≤K) (h₂ : s*dot x v≤K) (h₃ : s*dot y u≤K) (h₄ : s*dot y v≤K) :
    let S := K-s*dot (pairCenter x y) (pairCenter u v)
    (0≤S) ∧
    (-S≤s*dot (pairCenter x y) (pairAxis u v) ∧ s*dot (pairCenter x y) (pairAxis u v)≤S) ∧
    (-S≤s*dot (pairAxis x y) (pairCenter u v) ∧ s*dot (pairAxis x y) (pairCenter u v)≤S) ∧
    (-S≤s*dot (pairAxis x y) (pairAxis u v) ∧ s*dot (pairAxis x y) (pairAxis u v)≤S) := by
  intro S
  obtain ⟨A,B,C,D⟩ := scaled_paired_cross_terms x y u v s
  rw [A] at h₁
  rw [B] at h₂
  rw [C] at h₃
  rw [D] at h₄
  dsimp [S]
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
