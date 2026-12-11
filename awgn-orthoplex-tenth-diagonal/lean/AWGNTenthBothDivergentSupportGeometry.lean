import AWGNTenthActualTwoPairsThreeRegularBegin
import AWGNThreeGuardDisjointSupportRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 15000000 in
theorem TwoPairsThreeRegularDivergentPacket.both_support_geometry {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : TwoPairsThreeRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TwoPairsThreeRegularDivergentPacket base ω v L F y Z s K)
    (sp : ∀ t,0<s t) (z : ∀ r,(P.pk r).weight=0)
    (fg : ∀ i,F i∈base) (fa : ∀ i j k,F i≠L.A j k) (df : ∀ a i,L.D a≠F i) :
    let c := fun r=>P.b (Fin.castAdd f r)
    (∀ r,(P.pk r).val=(fun j=> -(coordinates (fun a=>v (L.D a)) (c r) j))) ∧
    (∀ r,∃ i,0<c r i) ∧
    (∀ r q,r≠q→∀ i,0<c r i→c q i=0) ∧
    (∀ r i j,0<c r i→dot (v (L.D i)) (y j)=0) := by
  classical
  intro c
  let V := fun i=>v (L.D i)
  let U := fun t r=>coordinates (fun i=>Z t (L.A r i)) ((P.pk r).α t)
  let Pr := fun t r=>orthogonalResidual (fun i=>P.W t ((P.pk r).p i)) ((P.pk r).h t) (U t r)
  let w := fun t r=>compactSiteWeight (fun _ : Fin 1=>Pr t r) 0
  let inv := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (L.D i)) 0
  have wp t r : 0≤w t r := le_of_lt (compact_weight_positive _ _)
  have wL r : RealConverges (fun t=>w t r) 0 := by simpa only [z r,id] using (P.pk r).weightL
  have vL r i : RealConverges (fun t=>w t r*Pr t r i) ((P.pk r).val i) := (P.pk r).valL i
  have rep r : (P.pk r).val=(fun j=> -(coordinates V (c r) j)) := by
    simpa only [V,c,Fin.addCases_left] using P.be (Fin.castAdd f r)
  have pos r : ∃ i,0<c r i := by
    apply Classical.byContradiction; intro all
    have eq : c r=(fun _=>0) := funext (fun i=>by have Q:=P.b0 (Fin.castAdd f r) i; change 0≤c r i at Q;have H:=fun h:0<c r i=>all ⟨i,h⟩;grind only)
    obtain ⟨j,hn⟩ := physical_covering_val_nonzero_of_weight_zero (simplex_covering_from_opposite_pair_five (P.pk r) (P.c r) (P.op r)) (z r)
    apply hn
    have vv := congrFun (rep r) j
    rw [eq] at vv
    change (P.pk r).val j=0
    simp only [AwgnFieldProjection.coordinates,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero] at vv
    grind only
  have pol r i : dot (V i) (P.pk r).val≤0 := by
    rw [dot_comm]
    exact normalized_relative_pair_score_nonpositive (fun t=>dot (U t r) (Z t (L.D i))) (fun t=>Pr t r) (fun t=>Z t (L.D i))
      (fun t=>w t r) (fun t=>inv t i) K 0 0 (P.pk r).val (V i)
      (covering_pair_external_relative_five (P.pk r) _ (L.dm i) (L.ad i r))
      (fun t=>wp t r) (fun _=>le_of_lt (compact_weight_positive _ _)) (wL r)
      (by simpa only [L.dz] using P.iw _ (L.dm i)) (by rw [AwgnFieldToolkit.mul_zero])
      (vL r) (P.iv _ (L.dm i))
  have cross r q (ne : r≠q) : dot (P.pk q).val (P.pk r).val≤0 := by
    exact normalized_relative_pair_score_nonpositive (fun t=>dot (U t q) (U t r)) (fun t=>Pr t q) (fun t=>Pr t r)
      (fun t=>w t q) (fun t=>w t r) K 0 0 (P.pk q).val (P.pk r).val
      (covering_pair_relative_cross_five (P.pk q) (P.pk r) (L.am r) (L.aa r q ne) (fun t=>le_of_lt (sp t)))
      (fun t=>wp t q) (fun t=>wp t r) (wL q) (wL r) (by rw [AwgnFieldToolkit.mul_zero]) (vL q) (vL r)
  have yp r j : dot (y j) (P.pk r).val≤0 := by
    rw [dot_comm]
    exact normalized_relative_pair_score_nonpositive (fun t=>dot (U t r) (Z t (F j))) (fun t=>Pr t r) (fun t=>Z t (F j))
      (fun t=>w t r) (fun _=>1) K 0 1 (P.pk r).val (y j)
      (covering_pair_external_relative_five (P.pk r) _ (fg j) (fa j r))
      (fun t=>wp t r) (fun _=>by grind only) (wL r) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul])
      (vL r) (fun i=>by simpa only [Lean.Grind.Semiring.one_mul] using P.yf j i)
  have ypol j i : dot (V i) (y j)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z t (L.D i)) (fun t=>Z t (F j))
      (fun t=>inv t i) _ _ K (fun _=>le_of_lt (compact_weight_positive _ _))
      (by simpa only [L.dz] using P.iw _ (L.dm i)) (P.iv _ (L.dm i)) (P.yf j)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (L.dm i) (fg j) (df i j))
  refine ⟨rep,pos,?_,?_⟩
  · intro r q ne
    refine orthogonal_polar_vectors_disjoint_supports V L.dd (c r) (c q) (P.b0 _) (P.sep _) ?_
    intro i ip
    have H := polar_guard_blocks_every_positive_coordinate V (c r) (P.pk q).val (P.pk r).val (P.b0 _) (rep r) (pol q) (cross r q ne) i ip
    have E : (P.pk q).val=(fun j=>(-1:R)*coordinates V (c q) j) := by rw [rep q];funext j;grind only
    rw [E,dot_scale_right_real] at H
    grind only
  · intro r i j ip
    exact polar_guard_blocks_every_positive_coordinate V (c r) (y j) (P.pk r).val (P.b0 _) (rep r) (ypol j) (yp r j) i ip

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
