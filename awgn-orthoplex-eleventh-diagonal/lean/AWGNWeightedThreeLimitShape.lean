import AWGNOppositeProjectionPreparation
import AWGNFifthThreeFourResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (IndexedRank OriginData orthogBlocks countSites gathered dot coordinates)

theorem lift_planar_pair_dependence {n : Nat} (Q : FixedOrthogonalMap (n+2))
    (x y : Fin (n+2)→R)
    (hx : ∀ i : Fin n,Q.run x (Fin.castAdd 2 i)=0)
    (hy : ∀ i : Fin n,Q.run y (Fin.castAdd 2 i)=0)
    (p q : R)
    (lx : p*(arbitraryOppositePoint (Q.run x)).x+q*(arbitraryOppositePoint (Q.run y)).x=0)
    (ly : p*(arbitraryOppositePoint (Q.run x)).y+q*(arbitraryOppositePoint (Q.run y)).y=0) :
    ∀ j,p*x j+q*y j=0 := by
  have Y : Q.run (vectorMix x y p q)=Q.run (fun _=>0) := by
    rw [Q.mix_preserve,fixed_orthogonal_map_zero]
    funext j
    refine Fin.addCases (fun i=>?_) (fun i=>?_) j
    · unfold vectorMix
      rw [hx,hy]
      grind only
    · have E : i=0 ∨ i=1 := by omega
      rcases E with E|E <;> subst i
      · exact lx
      · exact ly
  exact congrFun (orthogonal_map_injective Q _ _ Y)

theorem finite_three_coordinates_eval {d : Nat} (v : Fin 3→Fin d→R) (p q r : R) j :
    coordinates v (coeffThree p q r) j=p*v 0 j+q*v 1 j+r*v 2 j := by
  unfold coordinates
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
    AwgnFieldProjection.finSum_zero_size]
  change p*v 0 j+(q*v 1 j+(r*v 2 j+0))=_
  grind only

theorem lift_planar_three_dependence {n : Nat} (Q : FixedOrthogonalMap (n+2))
    (v : Fin 3→Fin (n+2)→R)
    (h : ∀ i (j : Fin n),Q.run (v i) (Fin.castAdd 2 j)=0)
    (p q r : R)
    (hx : p*(arbitraryOppositePoint (Q.run (v 0))).x+q*(arbitraryOppositePoint (Q.run (v 1))).x+
      r*(arbitraryOppositePoint (Q.run (v 2))).x=0)
    (hy : p*(arbitraryOppositePoint (Q.run (v 0))).y+q*(arbitraryOppositePoint (Q.run (v 1))).y+
      r*(arbitraryOppositePoint (Q.run (v 2))).y=0) :
    ∀ j,p*v 0 j+q*v 1 j+r*v 2 j=0 := by
  have E : Q.run (coordinates v (coeffThree p q r))=Q.run (fun _=>0) := by
    rw [fixed_orthogonal_map_coordinates,fixed_orthogonal_map_zero]
    funext j
    rw [finite_three_coordinates_eval]
    refine Fin.addCases (fun i=>?_) (fun i=>?_) j
    · rw [h,h,h]
      grind only
    · have E : i=0 ∨ i=1 := by omega
      rcases E with E|E <;> subst i
      · exact hx
      · exact hy
  have Q := orthogonal_map_injective Q _ _ E
  intro j
  rw [←finite_three_coordinates_eval,Q]

/-- Three nonzero nonacute rays in the actual common normal plane either
contain a positive opposite pair or positively span that plane. Positivity
and the cross inequalities refer to the original profiles. -/
theorem weighted_three_profiles_shape {m n : Nat}
    {V : Fin m→Fin (n+2)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (ho : L.Pairwise orthogBlocks) (rank : countSites C.keptBlocks=n)
    (v : Fin 3→Fin (n+2)→R)
    (normal : ∀ i j,dot (v i) (V j)=0)
    (nz : ∀ i,0<dot (v i) (v i))
    (off : ∀ i j,i≠j→dot (v i) (v j)≤0) :
    (∃ i j : Fin 3,i≠j ∧ ∃ p q:R,0<p ∧ 0<q ∧ ∀ l,p*v i l+q*v j l=0) ∨
    (0<dot (v 0) (v 0)*dot (v 1) (v 1)-dot (v 0) (v 1)*dot (v 0) (v 1) ∧
      ∃ p q r:R,0<p ∧ 0<q ∧ 0<r ∧ ∀ l,p*v 0 l+q*v 1 l+r*v 2 l=0) := by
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
  have H := PlanarAux.three_nonacute_nonzero_positive_span_or_opposite (z 0) (z 1) (z 2)
    (P 0) (P 1) (P 2) (S 0 1 (by decide)) (S 0 2 (by decide)) (S 1 2 (by decide))
  have lift i j (ne : i≠j) (opp : PlanarAux.OppositePlanarRays (z i) (z j)) :
      ∃ i j : Fin 3,i≠j ∧ ∃ p q:R,0<p ∧ 0<q ∧ ∀ l,p*v i l+q*v j l=0 := by
    obtain ⟨p,q,hp,hq,hx,hy⟩ := opp
    exact ⟨i,j,ne,p,q,hp,hq,lift_planar_pair_dependence Q (v i) (v j) (head i) (head j) p q hx hy⟩
  rcases H with H|H|H|⟨hd,p,q,r,hp,hq,hr,hx,hy⟩
  · exact Or.inl (lift 0 1 (by decide) H)
  · exact Or.inl (lift 0 2 (by decide) H)
  · exact Or.inl (lift 1 2 (by decide) H)
  · right
    have E := PlanarAux.perpendicular_identity (z 0) (z 1) (z 1)
    rw [ds,ds,ds] at E
    have sq : 0<PlanarAux.perp (z 0) (z 1)*PlanarAux.perp (z 0) (z 1) := by
      let p := PlanarAux.perp (z 0) (z 1)
      by_cases a : 0<p
      · exact AwgnFieldToolkit.mul_pos a a
      · have P : 0< -p := by grind only
        have Q := AwgnFieldToolkit.mul_pos P P
        change 0<p*p
        grind only
    exact ⟨by grind only, p,q,r,hp,hq,hr,lift_planar_three_dependence Q v head p q r hx hy⟩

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
