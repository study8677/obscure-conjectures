import AWGNIndependentPolarProjection
import AWGNFixedNormalCompressionGeneral
import AWGNPreparedTwoBlockRelativeScore

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)

set_option maxHeartbeats 10000000 in
theorem bounded_compact_family_drop_independent_divergent {n d h f : Nat}
    (W : Fin n→Fin (n+(d+h))→R) (WI : CoordinateIndependent W)
    (M P : Nat→Fin f→Fin (n+(d+h))→R) (Y : Nat→Fin h→Fin (n+(d+h))→R)
    (a : Fin f→Fin (n+(d+h))→R) (b : Fin h→Fin (n+(d+h))→R)
    (w : Nat→Fin f→R) (z : Nat→Fin h→R) (Ω : Fin f→R) (K : R)
    (w0 : ∀ t i,0≤w t i) (z0 : ∀ t i,0≤z t i)
    (Ωp : ∀ i,0<Ω i)
    (wl : ∀ i,RealConverges (fun t=>w t i) (Ω i))
    (zl : ∀ i,RealConverges (fun t=>z t i) 0)
    (al : ∀ i j,RealConverges (fun t=>w t i*P t i j) (a i j))
    (bl : ∀ i j,RealConverges (fun t=>z t i*Y t i j) (b i j))
    (an : ∀ i j,dot (W i) (a j)=0) (bn : ∀ i j,dot (W i) (b j)=0)
    (bi : CoordinateIndependent b)
    (bb : ∀ i j,i≠j→dot (b i) (b j)≤0)
    (relF : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (M t i) (M t j)) (fun t=>dot (P t i) (P t j)) K)
    (relD : ∀ i j,∃ u : Nat→R,RelativeScoreTail u (fun t=>dot (Y t i) (P t j)) K) :
    HasTargetDotEdges (f-d) M := by
  let x := fun i j=>a i j/Ω i
  have xl i j : RealConverges (fun t=>P t i j) (x i j) :=
    recovery_limit_when_weight_positive _ _ _ _ (Ωp i) (wl i) (al i j)
  have xn i j : dot (W i) (x j)=0 := by
    have E : x j=(fun k=>(1/Ω j)*a j k) := by funext k;dsimp [x];grind only
    rw [E,dot_scale_right_real,an,AwgnFieldToolkit.mul_zero]
  have pol i j : dot (b i) (x j)≤0 := by
    obtain ⟨u,H⟩ := relD i j
    have B := normalized_relative_pair_score_nonpositive u (fun t=>Y t i) (fun t=>P t j)
      (fun t=>z t i) (fun t=>w t j) K 0 (Ω j) (b i) (a j) H
      (fun t=>z0 t i) (fun t=>w0 t j) (zl i) (wl j) (by rw [AwgnFieldToolkit.zero_mul]) (bl i) (al j)
    have E : x j=(fun k=>(1/Ω j)*a j k) := by funext k;dsimp [x];grind only
    have P := inverse_positive_of_positive _ (Ωp j)
    rw [E,dot_scale_right_real]
    have G := AwgnFieldToolkit.mul_le_mul_of_nonneg_left B (AwgnFieldToolkit.le_of_lt P)
    rwa [AwgnFieldToolkit.mul_zero] at G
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
  apply target_dot_edges_of_compression M C (fun e=>dot (x e.1) (x e.2))
  · intro i j ne
    exact relative_score_tail_limit (relF i j ne) (limit_dot _ _ _ _ (xl i) (xl j))
  · intro i j _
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
