import AWGNFiveCoreGuardAndLineSpanning
import AWGNOpposedSponsorsLeaveOneGuardRay
import AWGNFiveCoreGuardAndLineSpanning
import AWGNSimplexCoveringPairAdapterSevenResidual
import AWGNSimplexFamilyCompactPolarGeometrySevenResidual
import AWGNFourteenthActualFivePairsOneRegularBeginSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 19000000 in
theorem FivePairsOneRegularMultiMacroPacketSevenResidual.third_diverger_is_guard_opposed_seven {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {A : Fin 5→Fin 2→CentroidBlock m} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FivePairsOneRegularMultiMacroPacketSevenResidual base ω v A F y Z s K)
    (sp : ∀ t,0<s t) (ag : ∀ i j,A i j∈base) (aa : ∀ i j,i≠j→∀ u w,A i u≠A j w)
    (Fgood : ∀ i,F i∈base) (fi : Function.Injective F) (fa : ∀ i j u,F i≠A j u)
    (D : CentroidBlock m) (dg : D∈base) (da : ∀ i j,D≠A i j) (df : ∀ i,D≠F i)
    (dz : ω D=0) (dp : 0<dot (v D) (v D))
    (az : ∀ i j,ω (A i j)=0) (l : Fin 5→Fin 2→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (ei : CoordinateIndependent (fun i=>v (A i 1))) (ed : ∀ i,dot (v (A i 1)) (v D)=0)
    (r j k : Fin 5) (kr : k≠r) (kj : k≠j)
    (rz : (P.pk r).weight=0) (jz : (P.pk j).weight=0) (kz : (P.pk k).weight=0)
    (c : R) (cp : 0<c) (opp : (P.pk r).val=(fun a=> -(c*(P.pk j).val a))) :
    ∃ β:R,0<β ∧ (P.pk k).val=(fun a=> -(β*v D a)) := by
  let good := fun D=>D∈base
  let p := fun i=>simplex_covering_from_opposite_pair_sevenResidual (P.pk i) (P.c i) (P.op i)
  let q := (P.pk j).val
  let pick : Fin 5→Sigma (fun _ : Fin 5=>Fin (1+1)) := fun i=>⟨i,1⟩
  obtain ⟨xW,xE,xD,_,_⟩ := simplex_family_compact_polar_geometry_seven (fun _ : Fin 5=>1+1)
    P.W P.W0 P.WL Z P.o good A ag aa F Fgood fi fa s K P.H P.Q P.Sa P.Ga P.frame ω v az l lp lz
    pick D dg dz da df id (fun t=>Nat.lt_succ_self t) p y P.yf P.iw P.iv
  have qn := physical_covering_val_nonzero_of_weight_zero (p j) jz
  have qp : 0<dot q q := by
    have ps := AwgnFieldProjection.dot_self_nonneg q
    apply Classical.byContradiction
    intro neg
    have z : dot q q=0 := by grind only
    obtain ⟨i,ne⟩ := qn
    exact ne (AwgnFieldProjection.dot_self_eq_zero _ z i)
  have qD : dot (v D) q=0 := by
    have rd : dot (v D) (P.pk r).val≤0 := by simpa only [p,simplex_covering_from_opposite_pair_sevenResidual,Fin.addCases_left] using xD (Fin.castAdd f r)
    have J : dot (v D) q≤0 := by simpa only [q,p,simplex_covering_from_opposite_pair_sevenResidual,Fin.addCases_left] using xD (Fin.castAdd f j)
    rw [opp,show (fun a=> -(c*(P.pk j).val a))=(fun a=>(-c)*q a) by funext a;dsimp [q];grind only,
      AwgnCompletion.dot_scale_right_real] at rd
    have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show c≠0 by grind only)
    have E := AwgnFieldToolkit.mul_nonneg (le_of_lt cp) (show 0≤ -dot (v D) q by grind only)
    have B := congrArg (fun t:R=>t*(1/c)) (show (-c)*dot (v D) q=0 by grind only)
    grind only
  let F₀ := fun _ : Fin 1=>q
  let E := fun i=>v (A i 1)
  let refs : (i : Fin 5)→Fin ((fun _ : Fin 5=>0) i+1)→Fin (n+7)→R := fun i _=>E i
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.Sa P.Ga P.frame
  have norm D (h : good D) i : dot (P.W0 i) (v D)=0 := geo.2.1 _ h _ _
    (fun t=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv D h) i
  have eQ i : dot (E i) q=0 := by simpa only [p,simplex_covering_from_opposite_pair_sevenResidual,q,E,pick,Fin.addCases_left] using xE i (Fin.castAdd f j)
  have span (x : Fin (n+7)→R) (xw : ∀ i,dot (P.W0 i) x=0) (xq : ∀ u : Fin 1,dot (F₀ u) x=0)
      (xe : ∀ i j,dot (refs i j) x=0) (xd : dot (v D) x=0) : x=(fun _=>0) :=
    five_core_guard_and_line_spanning_seven P.W0 E (v D) q geo.1 ei dp qp
      (fun i j=>norm _ (ag j 1) i) (norm _ dg) ed (P.pk j).Wval eQ qD x xw (fun i=>xe i 0) xd (xq 0)
  let positive := HistoricalGuardSponsor.ofCover (p r) (ag r) sp q c cp rz opp
  let negative := HistoricalGuardSponsor.ofCover (p j) (ag j) sp (fun l=> -q l) 1 (by grind only) jz
    (show (p j).val=(fun l=> -((1:R)*(-q l))) by funext l;change q l=_;grind only)
  have Q0 : dot q (P.pk k).val=0 := simplex_covering_no_return_from_opposed_sponsors (p k) q sp positive negative
    (fun i j=>aa r k (Ne.symm kr) i j) (fun i u=>aa j k (Ne.symm kj) i u)
  obtain ⟨β,b0,z⟩ := full_span_with_one_guard_polar_ray (fun _ : Fin 5=>0) P.W0 F₀ refs (v D) dp
    (norm _ dg) (fun _=>by rwa [dot_comm]) (fun i _=>ed i) span (P.pk k).val (P.pk k).Wval (fun _=>Q0)
    (fun i _=>by simpa only [p,simplex_covering_from_opposite_pair_sevenResidual,refs,E,pick,Fin.addCases_left] using xE i (Fin.castAdd f k))
    (by simpa only [p,simplex_covering_from_opposite_pair_sevenResidual,Fin.addCases_left] using xD (Fin.castAdd f k))
  have bn : β≠0 := by
    intro z0
    obtain ⟨j,ne⟩ := physical_covering_val_nonzero_of_weight_zero (p k) kz
    exact ne (by change (P.pk k).val j=0;rw [congrFun z j,z0,AwgnFieldToolkit.zero_mul])
  exact ⟨-β,by grind only,by simpa only [z] using (show (fun j=>β*v D j)=(fun j=> -((-β)*v D j)) by funext j;grind only)⟩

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
