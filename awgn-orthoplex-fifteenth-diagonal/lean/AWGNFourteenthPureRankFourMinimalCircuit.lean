import AWGNMinimalNonacutePositiveCircuit
import AWGNFourteenthLowPureActiveSupportSevenResidual
import AWGNSimplexFamilyCompactPairGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 12000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.pure_rank_four_minimal_circuit_seven {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (ha : B.a=4) (hb : B.b=0)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    ∃ (a : Nat) (J : Fin (a+1)→Fin B.q) (c : Fin (a+1)→R),
      (a=1 ∨ a=2 ∨ a=3) ∧ Function.Injective J ∧
      (∀ i,(P.cov (J i)).pk.weight=0) ∧ (∀ i,0<c i) ∧
      coordinates (fun i=>(P.cov (J i)).pk.val) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>(P.cov (J (omitFamilyIndex j i))).pk.val)) ∧
      (∀ i j,dot (P.cov (J i)).pk.val (y j)=0) := by
  let good := fun D=>D∈base
  let p := fun i=>(P.cov i).pk
  let R0 := fun i : Fin 4=>B.pick (Fin.cast ha.symm i)
  let E := fun i=>v (B.A (R0 i).1 (R0 i).2)
  have ei : CoordinateIndependent E := independent_rows_cast ha.symm _ B.ei
  have geom := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz R0 id
    (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have ew i j : dot (P.W0 i) (E j)=0 := geo.2.1 _ (B.am (R0 j).1 (R0 j).2) _ _
      (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am (R0 j).1 (R0 j).2)) i
  let W := joinVectors P.W0 E
  have wi : CoordinateIndependent W := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 ei ew
  have wn i j : dot (W j) (p i).val=0 := Fin.addCases (motive:=fun j=>dot (W j) (p i).val=0)
    (fun u=>by simpa only [W,joinVectors,Fin.addCases_left] using (p i).Wval u)
    (fun u=>by simpa only [W,joinVectors,Fin.addCases_right,Fin.addCases_left] using geom.2.1 u (Fin.castAdd f i)) j
  obtain ⟨a,I,c,ahi,Ii,Iz,cp,cz⟩ := B.pure_low_active_support hb P dep
  let V := fun i : Fin a=>(p (I i)).val
  let U := fun t i=>coordinates (fun u=>Z t (B.A i u)) ((p i).α t)
  let Q := fun t i=>orthogonalResidual (fun u=>P.W t ((p i).p u)) ((p i).h t) (U t i)
  let w := fun t i=>compactSiteWeight (fun _ : Fin 1=>Q t i) 0
  have nonac i j (ne : i≠j) : dot (V i) (V j)≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Q t (I i)) (fun t=>Q t (I j))
      (fun t=>w t (I i)) (fun t=>w t (I j)) K 0 0 (V i) (V j)
      (covering_simplex_relative_cross (p (I i)) (p (I j)) (B.am (I j)) (B.dis (I j) (I i) (fun e=>ne (Ii e.symm))) P.frame.2.1)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (Iz i ▸ (p (I i)).weightL) (Iz j ▸ (p (I j)).weightL) (by rw [AwgnFieldToolkit.zero_mul])
      (p (I i)).valL (p (I j)).valL
  have VD : ¬CoordinateIndependent V := by
    intro independent
    let i : Fin a := ⟨0,by omega⟩
    have J := independent c (fun j=>congrFun cz j) i
    have G := cp i
    grind only
  have nz i : ∃ j,V i j≠0 := physical_covering_val_nonzero_of_weight_zero (p (I i)) (Iz i)
  obtain ⟨d,J,c,lo,hi,Ji,cp,cz,bas⟩ := minimal_nonacute_positive_circuit_in_normal_codim_three
    (n:=n+4) W wi V (fun i j=>wn (I i) j) nz nonac VD
  have pol i j : dot (V (J i)) (y j)≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Q t (I (J i))) (fun t=>Z t (B.F j))
      (fun t=>w t (I (J i))) (fun _=>1) K 0 1 (V (J i)) (y j)
      (covering_simplex_external_relative (p (I (J i))) _ (B.fm j) (B.fa j (I (J i))))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
      (Iz (J i) ▸ (p (I (J i))).weightL) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul])
      (p (I (J i))).valL (fun a=>by simpa only [Lean.Grind.Semiring.one_mul] using yl j a)
  have zo i j := positive_dependency_polar_is_orthogonal (fun u=>V (J u)) c cp cz (y j) (fun u=>pol u j) i
  exact ⟨d,fun i=>I (J i),c,by omega,(fun i j e=>Ji (Ii e)),(fun i=>Iz (J i)),cp,cz,bas,zo⟩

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
