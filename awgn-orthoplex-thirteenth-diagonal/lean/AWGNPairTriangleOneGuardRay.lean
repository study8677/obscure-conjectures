import AWGNPairTriangleProbeSpanTerminal
import AWGNSingleUnusedPolarRay

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 13500000 in
theorem PairTriangleTwoRegularDivergentPacket.one_guard_free_ray {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : PairTriangleTwoRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : PairTriangleTwoRegularDivergentPacket base ω v L F y Z s K) (mass : ∀ D∈base,ω D+coordSize (v D)=1)
    (i q : Fin 2) (same : dot (v (L.D (other_polar_label i))) (v (L.D i))=0)
    (bPerp : dot (v (L.D i)) (P.pk q).val=0) (fPerp : ∀ a,dot (v (L.D i)) (y a)=0) :
    let V := fun i=>v (L.D i)
    let g := V (other_polar_label i)
    (∃ c:R,0≤c ∧ ∀ j,(P.pk q).val j= -(c*g j)) ∧
    (∀ a,∃ c:R,0≤c ∧ ∀ j,y a j= -(c*g j)) ∧
    (∀ x : Fin (n+5)→R,
      (∀ i,dot (P.W0 i) x=0)→(∀ i j,dot (v (L.A i j)) x=0)→
      dot (V i) x=0→dot g x≤0→∃ c:R,0≤c ∧ ∀ j,x j= -(c*g j)) := by
  intro V g
  have og a : 0<dot (V a) (V a) := by
    apply centroid_heavy_self_positive
    have E := mass _ (L.dm a)
    rwa [L.dz,AwgnFieldToolkit.zero_add] at E
  have off a b (ne : a≠b) : dot (V a) (V b)=0 := by
    rcases two_polar_label_covers i a with h|h <;> rcases two_polar_label_covers i b with e|e
    · exact False.elim (ne (h.trans e.symm))
    · rw [h,e,dot_comm];exact same
    · rw [h,e];exact same
    · exact False.elim (ne (h.trans e.symm))
  have bRep : (P.pk q).val=(fun j=> -(coordinates V (P.b (Fin.castAdd f q)) j)) := by
    simpa only [Fin.addCases_left] using P.be (Fin.castAdd f q)
  have yRep a : y a=(fun j=> -(coordinates V (P.b (Fin.natAdd 2 a)) j)) := by
    simpa only [Fin.addCases_right] using P.be (Fin.natAdd 2 a)
  refine ⟨two_polar_negative_combination_perp_is_single_ray V og off i _ bPerp _ (P.b0 _) bRep,
    (fun a=>two_polar_negative_combination_perp_is_single_ray V og off i _ (fPerp a) _ (P.b0 _) (yRep a)),?_⟩
  intro x xW xA xi xg
  let E := fun i=>v (L.A (pairTriangleTail i).1 (pairTriangleTail i).2)
  let Head := joinVectors P.W0 E
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.Sa P.Ga P.frame
  have norm D (dg : D∈base) i : dot (P.W0 i) (v D)=0 :=
    geom.2.1 _ dg _ _ (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _)
      (P.iv _ dg) i
  have HI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 L.ei
    (fun i j=>norm _ (L.am _ _) i)
  have HV a b : dot (Head a) (V b)=0 := Fin.addCases (motive:=fun a=>dot (Head a) (V b)=0)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using norm _ (L.dm b) a)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_right] using L.eo (pairTriangleTail a).1 (pairTriangleTail a).2 b) a
  have XH a : dot (Head a) x=0 := Fin.addCases (motive:=fun a=>dot (Head a) x=0)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using xW a)
    (fun a=>by simpa only [Head,joinVectors,Fin.addCases_right] using xA (pairTriangleTail a).1 (pairTriangleTail a).2) a
  exact two_polar_active_perp_negative_inactive_ray Head HI V L.dd HV og off i x XH xi xg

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
