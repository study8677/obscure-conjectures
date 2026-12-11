import AWGNNormalPlaneGraph

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_sub dot_add_right basisVec dot_self_nonneg dot_self_eq_zero)

noncomputable def normalGraphX {m : Nat} (A : Fin m→Fin (m+2)→R)
    (h : TrivialKernel (normalHead A)) : Fin (m+2)→R :=
  normalGraph A h (basisVec (0:Fin 2))

noncomputable def normalGraphRawY {m : Nat} (A : Fin m→Fin (m+2)→R)
    (h : TrivialKernel (normalHead A)) : Fin (m+2)→R :=
  normalGraph A h (basisVec (1:Fin 2))

noncomputable def normalGraphSlope {m : Nat} (A : Fin m→Fin (m+2)→R)
    (h : TrivialKernel (normalHead A)) : R :=
  dot (normalGraphX A h) (normalGraphRawY A h)/dot (normalGraphX A h) (normalGraphX A h)

noncomputable def normalGraphY {m : Nat} (A : Fin m→Fin (m+2)→R)
    (h : TrivialKernel (normalHead A)) : Fin (m+2)→R :=
  fun j=>normalGraphRawY A h j-normalGraphSlope A h*normalGraphX A h j

theorem normal_graph_x_tail {m : Nat} (A : Fin m→Fin (m+2)→R)
    (h : TrivialKernel (normalHead A)) :
    normalTail (normalGraphX A h) 0=1 ∧ normalTail (normalGraphX A h) 1=0 := by
  unfold normalGraphX
  rw [normal_tail_graph]
  simp [basisVec]

theorem normal_graph_y_tail {m : Nat} (A : Fin m→Fin (m+2)→R)
    (h : TrivialKernel (normalHead A)) :
    normalTail (normalGraphY A h) 0= -normalGraphSlope A h ∧ normalTail (normalGraphY A h) 1=1 := by
  have X := normal_graph_x_tail A h
  have Y : normalTail (normalGraphRawY A h) 0=0 ∧ normalTail (normalGraphRawY A h) 1=1 := by
    unfold normalGraphRawY
    rw [normal_tail_graph]
    simp [basisVec]
  constructor
  · change normalTail (normalGraphRawY A h) 0-normalGraphSlope A h*normalTail (normalGraphX A h) 0=_
    rw [Y.1,X.1]
    grind
  · change normalTail (normalGraphRawY A h) 1-normalGraphSlope A h*normalTail (normalGraphX A h) 1=_
    rw [Y.2,X.2]
    grind

theorem normal_graph_frame {m : Nat} (A : Fin m→Fin (m+2)→R)
    (h : TrivialKernel (normalHead A)) :
    let X := normalGraphX A h
    let Y := normalGraphY A h
    (∀ i,dot (A i) X=0) ∧ (∀ i,dot (A i) Y=0) ∧
    0<dot X X ∧ 0<dot Y Y ∧ dot X Y=0 := by
  intro X Y
  have X0 i : dot (A i) X=0 := normal_graph_orthogonal A h _ i
  have Y0 i : dot (A i) Y=0 := by
    change dot (A i) (fun j=>normalGraphRawY A h j-normalGraphSlope A h*X j)=0
    have E : dot (A i) (normalGraphRawY A h)=0 := normal_graph_orthogonal A h _ i
    rw [dot_sub,dot_scale_right_real,E,X0]
    grind
  have xpos : 0<dot X X := by
    have H := dot_self_nonneg X
    by_cases Q : dot X X=0
    · have J := dot_self_eq_zero X Q (Fin.natAdd m (0:Fin 2))
      have T := (normal_graph_x_tail A h).1
      change X (Fin.natAdd m (0:Fin 2))=1 at T
      grind
    · grind
  have ypos : 0<dot Y Y := by
    have H := dot_self_nonneg Y
    by_cases Q : dot Y Y=0
    · have J := dot_self_eq_zero Y Q (Fin.natAdd m (1:Fin 2))
      have T := (normal_graph_y_tail A h).2
      change Y (Fin.natAdd m (1:Fin 2))=1 at T
      grind
    · grind
  refine ⟨X0,Y0,xpos,ypos,?_⟩
  change dot X (fun j=>normalGraphRawY A h j-normalGraphSlope A h*X j)=0
  rw [dot_sub,dot_scale_right_real]
  have E : normalGraphSlope A h*dot X X=dot X (normalGraphRawY A h) :=
    AwgnFieldToolkit.div_mul_cancel (by have H:=xpos;grind)
  rw [E]
  grind

theorem normal_graph_frame_representation {m : Nat} (A : Fin m→Fin (m+2)→R)
    (h : TrivialKernel (normalHead A)) (z : Fin (m+2)→R) (hz : ∀ i,dot (A i) z=0) :
    let η := normalTail z 1
    let ξ := normalTail z 0+η*normalGraphSlope A h
    z=(fun j=>ξ*normalGraphX A h j+η*normalGraphY A h j) := by
  intro η ξ
  let q := fun j=>ξ*normalGraphX A h j+η*normalGraphY A h j
  have H := normal_graph_frame A h
  have hq i : dot (A i) q=0 := by
    dsimp [q]
    rw [dot_add_right,dot_scale_right_real,dot_scale_right_real,H.1,H.2.1]
    grind
  have e : normalTail z=normalTail q := by
    funext i
    have Q : i=0 ∨ i=1 := by omega
    have X := normal_graph_x_tail A h
    have Y := normal_graph_y_tail A h
    rcases Q with eq|eq
    · subst i
      change normalTail z 0=ξ*normalTail (normalGraphX A h) 0+η*normalTail (normalGraphY A h) 0
      rw [X.1,Y.1]
      dsimp [ξ]
      grind
    · subst i
      change normalTail z 1=ξ*normalTail (normalGraphX A h) 1+η*normalTail (normalGraphY A h) 1
      rw [X.2,Y.2]
      dsimp [η]
      grind
  exact normal_graph_same_tail A h z q hz hq e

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
