import AWGNIndependentDivergentTargetCast

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 8500000 in
theorem finite_score_target_after_independent_polar_drop {n d h f r : Nat}
    (size : n+(d+h)=r)
    (W : Fin n→Fin r→R) (WI : CoordinateIndependent W)
    (M : Nat→Fin f→Fin r→R) (x : Fin f→Fin r→R) (b : Fin h→Fin r→R)
    (xn : ∀ i j,dot (W i) (x j)=0) (bn : ∀ i j,dot (W i) (b j)=0)
    (bi : CoordinateIndependent b) (bb : ∀ i j,i≠j→dot (b i) (b j)≤0)
    (pol : ∀ i j,dot (b i) (x j)≤0)
    (lim : ∀ i j,i≠j→RealConverges (fun t=>dot (M t i) (M t j)) (dot (x i) (x j))) :
    HasTargetDotEdges (f-d) M := by
  subst r
  obtain ⟨T,eq,ti⟩ := fixed_normal_subspace_dot_compression W WI
  let negB := fun i j=> -(T (b i) j)
  have ni : CoordinateIndependent negB := by
    intro c hz i
    have H := ti b (fun i j=>bn j i) bi c
    apply H _ i
    intro k
    have eq : (fun i=>c i*negB i k)=(fun i=>(-1:R)*(c i*T (b i) k)) := by funext i;dsimp [negB];grind only
    have hz' := hz k
    rw [eq,AwgnFieldProjection.finSum_scale] at hz'
    grind only
  have e i : negB i=(fun j=>(-1:R)*T (b i) j) := by funext j;dsimp [negB];grind only
  have nc i j (ne : i≠j) : dot (negB i) (negB j)≤0 := by
    rw [e i,e j,dot_scale_left_real,dot_scale_right_real,eq _ _ (fun k=>bn k i)]
    have H := bb i j ne
    grind only
  have np i j (_ : j∈List.finRange f) : 0≤dot (negB i) (T (x j)) := by
    rw [e i,dot_scale_left_real,eq _ _ (fun k=>bn k i)]
    have H := pol i j
    grind only
  obtain ⟨C,dom⟩ := independent_polar_projection_dot_le (fun i=>T (x i)) (List.finRange f) negB ni nc np
  apply target_dot_edges_of_compression M C (fun e=>dot (x e.1) (x e.2)) lim
  intro i j _
  have dom' := dom i (List.mem_finRange i) j (List.mem_finRange j)
  rwa [eq _ _ (fun k=>xn k i)] at dom'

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
