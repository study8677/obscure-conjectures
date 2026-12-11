import AWGNWeightedThreeLimitShape

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (IndexedRank OriginData orthogBlocks countSites gathered dot coordinates)

/-- The four nonacute heavy vectors are exactly two opposite pairs
on orthogonal lines, expressed in the original coordinates. -/
theorem weighted_four_profiles_shape {m n : Nat}
    {V : Fin m→Fin (n+2)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (ho : L.Pairwise orthogBlocks) (rank : countSites C.keptBlocks=n)
    (v : Fin 4→Fin (n+2)→R)
    (normal : ∀ i j,dot (v i) (V j)=0)
    (nz : ∀ i,0<dot (v i) (v i))
    (off : ∀ i j,i≠j→dot (v i) (v j)≤0) :
    ∃ i j k : Fin 3,i≠j ∧ i≠k ∧ j≠k ∧
      (∃ p q:R,0<p ∧ 0<q ∧ ∀ l,p*v 0 l+q*v i.succ l=0) ∧
      (∃ p q:R,0<p ∧ 0<q ∧ ∀ l,p*v j.succ l+q*v k.succ l=0) ∧
      dot (v 0) (v j.succ)=0 ∧ dot (v 0) (v k.succ)=0 := by
  have I := AwgnFieldProjection.independent_gathered C.keptBlocks C.kept_summary.2.2.1 (C.kept_orthogonal ho)
  let G := fun i : Fin n=>gathered C.keptBlocks (Fin.cast rank.symm i)
  obtain ⟨Q,qQ⟩ := independent_rows_normal_is_fixed_plane G (independent_rows_cast rank.symm _ I)
  have head i j : Q.run (v i) (Fin.castAdd 2 j)=0 := by
    apply qQ
    intro l
    dsimp [G]
    rw [C.keptOrigins.orderedIx_gathered]
    exact normal _ _
  let z := fun i=>arbitraryOppositePoint (Q.run (v i))
  have ds i j : PlanarAux.score (z i) (z j)=dot (v i) (v j) := by
    unfold z
    rw [←arbitrary_opposite_point_score (head i),Q.dot_preserve]
  have P i : 0<PlanarAux.score (z i) (z i) := by rw [ds]; exact nz i
  have S i j (ne : i≠j) : PlanarAux.score (z i) (z j)≤0 := by rw [ds]; exact off i j ne

  obtain ⟨i,j,k,ij,ik,jk,hA,hB,ab,ac⟩ := PlanarAux.four_nonacute_nonzero_are_cross z P S
  obtain ⟨p,q,hp,hq,hx,hy⟩ := hA
  obtain ⟨p',q',hp',hq',hx',hy'⟩ := hB
  exact ⟨i,j,k,ij,ik,jk,
    ⟨p,q,hp,hq,lift_planar_pair_dependence Q _ _ (head 0) (head i.succ) p q hx hy⟩,
    ⟨p',q',hp',hq',lift_planar_pair_dependence Q _ _ (head j.succ) (head k.succ) p' q' hx' hy'⟩,
    (ds 0 j.succ).symm.trans ab,(ds 0 k.succ).symm.trans ac⟩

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
