import AWGNCodimTwoThreeDivergenceRoutes
import AWGNTenthLowPureActiveSupportSixResidual
import AWGNSimplexFamilyCompactPairGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 12000000 in
theorem TenthLowFamilyLabelsSixResidual.pure_rank_four_support_routes {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h) (ha : B.a=4) (hb : B.b=0)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (dep : B.dependent P) (y : Fin f→Fin (n+6)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    (∃ i j,i≠j ∧ (P.cov i).pk.weight=0 ∧ (P.cov j).pk.weight=0 ∧
      PositivePairCancellation (P.cov i).pk.val (P.cov j).pk.val) ∨
    (∃ i j l,i≠j ∧ i≠l ∧ j≠l ∧ (P.cov i).pk.weight=0 ∧ (P.cov j).pk.weight=0 ∧
      (P.cov l).pk.weight=0 ∧ PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (P.cov l).pk.val) := by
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
  have VP i : 0<dot (V i) (V i) := by
    have H := AwgnFieldProjection.dot_self_nonneg (V i)
    apply Classical.byContradiction
    intro bad
    have e : dot (V i) (V i)=0 := by grind only
    obtain ⟨j,ne⟩ := physical_covering_val_nonzero_of_weight_zero (p (I i)) (Iz i)
    exact ne (AwgnFieldProjection.dot_self_eq_zero _ e j)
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
  rcases orthogonal_normal_dependent_family_routes (n:=n+4) W wi V (fun i j=>wn (I i) j) VP nonac VD with
    ⟨i,j,ij,e⟩|⟨i,j,l,ij,il,jl,e⟩
  · exact Or.inl ⟨I i,I j,fun h=>ij (Ii h),Iz i,Iz j,e⟩
  · exact Or.inr ⟨I i,I j,I l,fun h=>ij (Ii h),fun h=>il (Ii h),fun h=>jl (Ii h),Iz i,Iz j,Iz l,e⟩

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
