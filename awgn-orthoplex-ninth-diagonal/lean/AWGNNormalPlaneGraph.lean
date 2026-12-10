import AWGNOrthogonalProjection
import AWGNRankOneRelativeError
import AWGNPlanarPolarBranches

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_sub dot_add_right finSum finSum_partition matVec basisVec)

def normalHead {m g : Nat} (A : Fin m→Fin (m+g)→R) : Fin m→Fin m→R :=
  fun i j=>A i (Fin.castAdd g j)

def normalTail {m g : Nat} (x : Fin (m+g)→R) : Fin g→R :=
  fun i=>x (Fin.natAdd m i)

noncomputable def normalTailRhs {m g : Nat} (A : Fin m→Fin (m+g)→R) (w : Fin g→R) : Fin m→R :=
  fun i=> -dot (normalTail (A i)) w

noncomputable def normalGraph {m g : Nat} (A : Fin m→Fin (m+g)→R)
    (h : TrivialKernel (normalHead A)) (w : Fin g→R) : Fin (m+g)→R :=
  Fin.addCases (linearSolve (normalHead A) h (normalTailRhs A w)) w

theorem normal_tail_graph {m g : Nat} (A : Fin m→Fin (m+g)→R)
    (h : TrivialKernel (normalHead A)) (w : Fin g→R) : normalTail (normalGraph A h w)=w := by
  funext i
  simp [normalTail,normalGraph]

theorem dot_axis_graph_splitting {m g : Nat} (A : Fin m→Fin (m+g)→R)
    (z : Fin (m+g)→R) (i : Fin m) :
    dot (A i) z=matVec (normalHead A) (fun j=>z (Fin.castAdd g j)) i+
      dot (normalTail (A i)) (normalTail z) := by
  unfold dot matVec
  rw [finSum_partition]
  rfl

theorem normal_graph_orthogonal {m g : Nat} (A : Fin m→Fin (m+g)→R)
    (h : TrivialKernel (normalHead A)) (w : Fin g→R) (i : Fin m) :
    dot (A i) (normalGraph A h w)=0 := by
  rw [dot_axis_graph_splitting,normal_tail_graph]
  have E : (fun j=>normalGraph A h w (Fin.castAdd g j))=linearSolve (normalHead A) h (normalTailRhs A w) := by
    funext j
    simp [normalGraph]
  rw [E,linearSolve_spec]
  unfold normalTailRhs
  grind

theorem normal_graph_recovers {m g : Nat} (A : Fin m→Fin (m+g)→R)
    (h : TrivialKernel (normalHead A)) (z : Fin (m+g)→R)
    (hz : ∀ i,dot (A i) z=0) : normalGraph A h (normalTail z)=z := by
  have E : matVec (normalHead A) (fun j=>z (Fin.castAdd g j))=normalTailRhs A (normalTail z) := by
    funext i
    have H := hz i
    rw [dot_axis_graph_splitting] at H
    unfold normalTailRhs
    grind
  have M := matVec_injective (normalHead A) h
    (linearSolve (normalHead A) h (normalTailRhs A (normalTail z)))
    (fun j=>z (Fin.castAdd g j)) (by rw [linearSolve_spec,E])
  funext j
  refine Fin.addCases (fun i=>?_) (fun i=>?_) j
  · simpa only [normalGraph,Fin.addCases_left] using congrFun M i
  · simp [normalGraph,normalTail]

theorem normal_graph_same_tail {m g : Nat} (A : Fin m→Fin (m+g)→R)
    (h : TrivialKernel (normalHead A)) (z q : Fin (m+g)→R)
    (hz : ∀ i,dot (A i) z=0) (hq : ∀ i,dot (A i) q=0)
    (e : normalTail z=normalTail q) : z=q := by
  rw [←normal_graph_recovers A h z hz,←normal_graph_recovers A h q hq,e]

theorem normal_head_eventually_trivial {m g : Nat} (A : Nat→Fin m→Fin (m+g)→R)
    (hA : ∀ i j,RealConverges (fun t=>A t i j) (basisVec (Fin.castAdd g i) j)) :
    ∃ N,∀ t,N≤t→TrivialKernel (normalHead (A t)) := by
  have E i j : basisVec (Fin.castAdd g i : Fin (m+g)) (Fin.castAdd g j)=eye m i j := by
    have H : (Fin.castAdd g j : Fin (m+g))=Fin.castAdd g i ↔ j=i := by
      constructor
      · intro e; exact Fin.ext (congrArg (fun u : Fin (m+g)=>u.val) e)
      · intro e; rw [e]
    simp [basisVec,eye,H,eq_comm]
  have hl i j : RealConverges (fun t=>normalHead (A t) i j) (eye m i j) := by
    have T := hA i (Fin.castAdd g j)
    rwa [E] at T
  obtain ⟨δ,hδ,N,H⟩ := near_identity_limit_box (fun t=>normalHead (A t)) hl
  exact ⟨N,fun t ht v hv i=>near_identity_no_kernel _ δ (by grind) (H t ht) v hv i⟩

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
