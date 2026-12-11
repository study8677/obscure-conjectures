import AWGNSimplexFamilyCompactHalfplaneFive
import AWGNEighthTwoPlaneSelector

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

theorem compact_positive_bulk_plane_raw_scores {d k : Nat}
    (Raw Pr : Nat→Fin k→Fin d→R) (s : Nat→Fin k→R) (u : Fin k→R)
    (kp : ∀ i,0<u i) (L : Fin k→Fin d→R) (Q : (Fin d→R)→Fin 2→R) (K : R)
    (QP : ∀ i j,dot (Q (L i)) (Q (L j))=dot (L i) (L j))
    (wL : ∀ i,RealConverges (fun t=>s t i) (u i))
    (zL : ∀ i j,RealConverges (fun t=>s t i*Pr t i j) (L i j))
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Pr t i) (Pr t j)) K) :
    let z := fun i j=>(1/u i)*Q (L i) j
    ∀ i j,i≠j→RealConverges (fun t=>dot (Raw t i) (Raw t j)) (dot (z i) (z j)) := by
  intro z i j ne
  have recover a l : RealConverges (fun t=>Pr t a l) ((1/u a)*L a l) := by
    have C := recovery_limit_when_weight_positive _ _ _ _ (kp a) (wL a) (zL a l)
    rwa [show (L a l)/(u a)=(1/u a)*L a l by grind only] at C
  have score := limit_dot _ _ _ _ (recover i) (recover j)
  have Eq : dot (fun l=>(1/u i)*L i l) (fun l=>(1/u j)*L j l)=dot (z i) (z j) := by
    unfold z
    rw [dot_scale_left_real,dot_scale_right_real,dot_scale_left_real,dot_scale_right_real,QP]
  exact relative_score_tail_limit (rel i j ne) (Eq ▸ score)

theorem compact_plane_one_polar_all_bounded_targets {d k : Nat}
    (Raw Pr : Nat→Fin (k+1)→Fin d→R) (s : Nat→Fin (k+1)→R) (u : Fin (k+1)→R)
    (kp : ∀ i,0<u i) (L : Fin (k+1)→Fin d→R) (Q : (Fin d→R)→Fin 2→R) (K : R)
    (QP : ∀ i j,dot (Q (L i)) (Q (L j))=dot (L i) (L j))
    (wL : ∀ i,RealConverges (fun t=>s t i) (u i))
    (zL : ∀ i j,RealConverges (fun t=>s t i*Pr t i j) (L i j))
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Pr t i) (Pr t j)) K)
    (p : Fin 2→R) (pp : 0<dot p p) (pol : ∀ i,dot p (Q (L i))≤0) :
    HasTargetDotEdges k Raw := by
  let z := fun i j=>(1/u i)*Q (L i) j
  have pol' i : dot p (z i)≤0 := by
    dsimp only [z]
    rw [dot_scale_right_real]
    have p := AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ (kp i))
    have h := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (pol i) p
    simpa only [AwgnFieldToolkit.mul_zero] using h
  obtain ⟨E,sz,orient,ne,sum⟩ := mixed_planar_bounded_macro_selector z p pp pol'
  have scores := compact_positive_bulk_plane_raw_scores Raw Pr s u kp L Q K QP wL zL rel
  exact ⟨E,sz,orient,ne,fun e=>dot (z e.1) (z e.2),fun e h=>scores _ _ (ne _ h),sum⟩

theorem compact_plane_two_independent_polars_bounded_targets {d k : Nat}
    (Raw Pr : Nat→Fin k→Fin d→R) (s : Nat→Fin k→R) (u : Fin k→R)
    (kp : ∀ i,0<u i) (L : Fin k→Fin d→R) (Q : (Fin d→R)→Fin 2→R) (K : R)
    (QP : ∀ i j,dot (Q (L i)) (Q (L j))=dot (L i) (L j))
    (wL : ∀ i,RealConverges (fun t=>s t i) (u i))
    (zL : ∀ i j,RealConverges (fun t=>s t i*Pr t i j) (L i j))
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Pr t i) (Pr t j)) K)
    (p q : Fin 2→R) (pp : 0<dot p p) (pq : dot p q≤0)
    (det : 0<dot p p*dot q q-dot p q*dot p q)
    (polp : ∀ i,dot p (Q (L i))≤0) (polq : ∀ i,dot q (Q (L i))≤0) :
    HasTargetDotEdges k Raw := by
  let z := fun i j=>(1/u i)*Q (L i) j
  have pol' (e : Fin 2→R) (pe : ∀ i,dot e (Q (L i))≤0) i : dot e (z i)≤0 := by
    dsimp only [z]
    rw [dot_scale_right_real]
    have p := AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ (kp i))
    have h := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (pe i) p
    simpa only [AwgnFieldToolkit.mul_zero] using h
  have nn := mixed_planar_two_polar_receivers_nonnegative z p q pp pq det (pol' p polp) (pol' q polq)
  have S := target_dot_edges_of_compression Raw (fun _ : Fin k=>fun _ : Fin 0=>(0:R))
    (fun e=>dot (z e.1) (z e.2)) (compact_positive_bulk_plane_raw_scores Raw Pr s u kp L Q K QP wL zL rel)
    (fun i j _=>by
      unfold dot
      rw [AwgnFieldProjection.finSum_zero_size]
      exact nn i j)
  rwa [Nat.sub_zero] at S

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
