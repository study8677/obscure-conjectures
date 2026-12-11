import AWGNFrameNormalizedProfileLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks)

theorem eventual_weighted_edge_retraction_energy {m d k n : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (P : Nat→List (Fin n×Fin n)) (f : Nat→(Fin n×Fin n)→CentroidBlock m×CentroidBlock m)
    (r : CentroidBlock m→Fin n)
    (dup : ∀ t,NoMixedOrientation (P t)) (ne : ∀ t e,e∈P t→e.1≠e.2)
    (ret : ∀ t e,r (f t e).1=e.1 ∧ r (f t e).2=e.2)
    (mem : ∀ t,∀ e∈P t,(f t e).1∈centroidBlocks C ∧ (f t e).2∈centroidBlocks C)
    (count : ∀ t,4*((k:R)*(k:R)-(k:R))≤8*((P t).length:R))
    (score : Nat→(Fin n×Fin n)→R)
    (mass : ∀ δ:R,0<δ→∃ N,∀ t,N≤t→-δ≤((P t).map (score t)).foldr (·+·) 0)
    (bound : ∀ t,∀ e∈P t,score t e≤dot (centroidCodeScaled X T t (f t e).1) (centroidCodeScaled X T t (f t e).2))
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  let K := 4*((k:R)*(k:R)-(k:R))
  have K0 : 0≤K := by
    cases k with
    | zero => dsimp [K]; grind
    | succ k =>
      have L := nat_real_le (show 1≤k+1 by omega)
      have P := AwgnFieldToolkit.mul_nonneg (nat_real_nonnegative (k+1)) (show (0:R)≤((k+1:Nat):R)-1 by grind)
      dsimp [K]
      grind
  intro ε he
  let η := ε/(8*(K+1))
  have ep : 0<η := by
    have P := AwgnFieldToolkit.mul_pos he (inverse_positive_of_positive (8*(K+1)) (by grind))
    dsimp [η]
    grind
  have Jη : 4*η*K≤ε/2 := by
    have E : η*(8*(K+1))=ε := AwgnFieldToolkit.div_mul_cancel (by grind)
    grind
  obtain ⟨N,H⟩ := all_singular_centroid_weight_bounds C reg X hX ho η ep
  obtain ⟨J,Q⟩ := mass (ε/16) (by grind)
  refine ⟨N+J,fun t ht=>?_⟩
  let L := (P t).map (f t)
  let B := centroidBlocks C
  have ml : ∀ e∈L,e.1∈B ∧ e.2∈B ∧ e.1≠e.2 := by
    intro e em
    obtain ⟨a,am,rfl⟩ := List.mem_map.mp em
    exact ⟨(mem t a am).1,(mem t a am).2,
      fun E=>ne t a am ((ret t a).1.symm.trans ((congrArg r E).trans (ret t a).2))⟩
  let G := fun (e : CentroidBlock m×CentroidBlock m)=>dot (centroidCodeScaled X T t e.1) (centroidCodeScaled X T t e.2)
  have E := weighted_selected_singular_energy (X t) (T t*T t) (1/4+η) (by grind) B
    (singular_only_centroid_sites_nodup C reg hfull) (fun B=>B.weight X t) (H t (by omega)).1
    (fun B _=>(moving_affine_centroid_weights (B.points X) t).1) (H t (by omega)).2 L
    (no_mixed_orientation_edge_retraction (P t) (f t) r (ret t) (dup t)) ml φ φ0 φ1
  have Gdef e : (T t*T t)*dot
      (coordinates (fun i=>X t (e.1.ix i)) (e.1.weight X t))
      (coordinates (fun i=>X t (e.2.ix i)) (e.2.weight X t))=G e := by
    unfold G centroidCodeScaled
    rw [dot_scale_left_real,dot_scale_right_real]
    have B := (moving_affine_centroid_weights (e.1.points X) t).2
    have D := (moving_affine_centroid_weights (e.2.points X) t).2
    change coordinates (fun i=>X t (e.1.ix i)) (e.1.weight X t)=e.1.center X t at B
    change coordinates (fun i=>X t (e.2.ix i)) (e.2.weight X t)=e.2.center X t at D
    rw [B,D]
    grind only
  dsimp only at E
  simp only [Gdef,L,List.length_map,List.map_map] at E
  have mono : ((P t).map (score t)).foldr (·+·) 0≤((P t).map (G ∘ f t)).foldr (·+·) 0 :=
    by
      have H := le_fold_scores_by_terms (P t) (score t) (G ∘ f t) 0 (fun e em=>by
        rw [show score t e-0=score t e by grind]; exact bound t e em)
      rw [AwgnFieldToolkit.mul_zero] at H
      grind only
  have Z := Q t (by omega)
  let S := orderedTangentEnergy φ (T t*T t) (X t)
  change K-ε≤S
  by_cases Sbig : K≤S
  · grind only
  · have A := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (show S≤K by grind only) (show 0≤4*η by grind only)
    have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_left E (show (0:R)≤4 by grind)
    change 4*(2*((P t).length:R)+2*((P t).map (G ∘ f t)).foldr (·+·) 0)≤4*((1/4+η)*S) at M
    have countT : K≤8*((P t).length:R) := count t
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
