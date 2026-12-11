import AWGNSingletonMixedNormalPlane
import AWGNWeightedMacroEnergy
import AWGNMacroScoreTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates dot finSum OriginData IndexedRank orthogBlocks)

/-- A divergent anchor determines a half-space for all finite limits.
An actual cap on projected scores is sufficient, even if those scores
are unbounded below and normalization rates are asymmetric. -/
theorem projected_polar_from_diverging_anchor {d : Nat}
    (Y Z : Nat→Fin d→R) (w : Nat→R) (p z : Fin d→R) (K : R)
    (w0 : ∀ t,0≤w t) (wl : RealConverges w 0)
    (pl : ∀ j,RealConverges (fun t=>w t*Y t j) (p j))
    (zl : ∀ j,RealConverges (fun t=>Z t j) (z j))
    (cap : ∀ t,dot (Y t) (Z t)≤K) : dot p z≤0 := by
  have U := limit_mul _ _ _ _ wl (limit_const K)
  rw [AwgnFieldToolkit.zero_mul] at U
  apply limit_preserves_le _ _ _ _ (limit_dot _ _ _ _ pl zl) U
  refine ⟨0,fun t _=>?_⟩
  rw [dot_scale_left_real]
  exact AwgnFieldToolkit.mul_le_mul_of_nonneg_left (cap t) (w0 t)

/-- Once the first opposing pair is represented by a bounded macro in
a two-polar common plane, all bounded receiver pairs give the whole
energy bound. This does not construct the physical projection. -/
theorem bounded_macro_two_polar_physical_lower {m n k a : Nat} (ha : 0<a)
    {V : Fin m→Fin (n+3)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+3)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (src : Fin k→Fin a→CentroidBlock m) (rt : CentroidBlock m→Fin k)
    (ret : ∀ i j,rt (src i j)=i) (mem : ∀ i j,src i j∈centroidBlocks C)
    (w : Nat→Fin k→Fin a→R) (w0 : ∀ t i j,0≤w t i j) (w1 : ∀ t i,finSum (w t i)=1)
    (Y : Nat→Fin k→Fin (n+3)→R) (z : Fin k→Fin (n+3)→R)
    (e p q : Fin (n+3)→R) (eh : ∀ i : Fin n,e (Fin.castAdd 3 i)=0) (ep : 0<dot e e)
    (ph : InCommonNormalPlane e p) (qh : InCommonNormalPlane e q) (pp : 0<dot p p)
    (zh : ∀ i,InCommonNormalPlane e (z i))
    (pc : ∀ i,dot p (z i)≤0) (qc : ∀ i,dot q (z i)≤0)
    (pq : dot p q≤0) (det : 0<dot p p*dot q q-dot p q*dot p q)
    (yl : ∀ i j,RealConverges (fun t=>Y t i j) (z i j))
    (K : R) (u b : Nat→R) (u0 : ∀ t,0≤u t) (b0 : ∀ t,0≤b t)
    (ul : RealConverges u 0) (bl : RealConverges b 0)
    (φ : R→R) (φ0 : ∀ v,0≤φ v) (φ1 : ∀ v,1+v≤φ v) :
    let M := fun t (i : Fin k)=>coordinates (fun j=>centroidCodeScaled X T t (src i j)) (w t i)
    (∀ t i j,i≠j→dot (M t i) (M t j)≤K) →
    (∀ t i j,i≠j→realAbs (dot (M t i) (M t j)-dot (Y t i) (Y t j))≤
      u t*(K-dot (M t i) (M t j))+b t) →
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro M cap err
  have pos := common_plane_independent_polar_products e p q z eh ep ph qh pp zh pc qc pq det
  apply weighted_macro_pairs_lower ha C full reg ho X hX T src rt ret mem w w0 w1
    (fun i j=>dot (z i) (z j)) (fun i j _=>pos i j) φ φ0 φ1
  intro i j ij
  exact raw_score_limit_of_projected K _ ul bl u0 b0 (fun t=>cap t i j ij)
    (limit_dot _ _ _ _ (yl i) (yl j)) (fun t=>err t i j ij)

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
