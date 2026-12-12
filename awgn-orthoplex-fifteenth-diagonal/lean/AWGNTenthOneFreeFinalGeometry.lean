import AWGNTenthOneFreeCompactLane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors)
open AwgnFieldToolkit (le_of_lt)

theorem TwoPairsThreeRegularDivergentPacket.last_free_guard_final_limit_zero {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : TwoPairsThreeRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TwoPairsThreeRegularDivergentPacket base ω v L F y Z s K)
    (r q : Fin 2) (rq : r≠q) (H : ThreeGuardPreparedMacro P r)
    (i j l : Fin 3) (ij : i≠j) (il : i≠l) (jl : j≠l)
    (hi : ∃ k,H.pick k=i) (co : R) (cp : 0<co)
    (eq : ∀ t,(P.pk q).val t= -(co*v (L.D j) t))
    (x : Fin (n+5)→R) (xW : ∀ i,dot (P.W0 i) x=0)
    (xE : ∀ k,dot (joinVectors H.E (fun _ : Fin 1=>v (L.D l)) k) x=0)
    (xP : ∀ k,dot (v (L.A q k)) x≤0) (xj : dot (v (L.D j)) x≤0) (xQ : dot x (P.pk q).val≤0) :
    x=(fun _=>0) := by
  have prev := H.known x (fun k=>by simpa only [joinVectors,Fin.addCases_left] using xE (Fin.castAdd 1 k))
  have new : dot (v (L.D l)) x=0 := by simpa only [joinVectors,Fin.addCases_right] using xE (Fin.natAdd H.h (0:Fin 1))
  have mate : dot (v (L.D j)) x=0 := by
    have e : (P.pk q).val=(fun t=>(-co)*v (L.D j) t) := funext (fun t=>by rw [eq];grind only)
    rw [e,dot_scale_right_real,dot_comm x] at xQ
    by_cases z : dot (v (L.D j)) x=0
    · exact z
    · have g := AwgnFieldToolkit.mul_pos cp (show 0< -dot (v (L.D j)) x by grind only)
      grind only
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
  have norm D (dg : D∈base) i : dot (P.W0 i) (v D)=0 :=
    geom.2.1 _ dg _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) i
  apply two_pair_three_polar_full_span P.W0 (fun r=>v (L.A r 0)) (fun a=>v (L.D a)) geom.1 L.ee L.dd
    (fun i r=>norm _ (L.am r 0) i) (fun i a=>norm _ (L.dm a) i) L.eo x xW
  · intro k
    rcases two_polar_label_covers r k with h|h
    · rw [h];exact prev.1
    · have qr : q=other_polar_label r := by
        rcases two_polar_label_covers r q with hq|hq
        · exact False.elim (rq hq.symm)
        · exact hq
      rw [h,←qr]
      exact positive_dependency_polar_is_orthogonal (fun i=>v (L.A q i)) (L.l q) (L.lp q) (L.lz q) x xP 0
  · intro k
    rcases three_distinct_guards_cover_indices i j l ij il jl k with h|h|h
    · obtain ⟨k',hk'⟩ := hi
      rw [h,←hk'];exact prev.2 k'
    · rw [h];exact mate
    · rw [h];exact new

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
