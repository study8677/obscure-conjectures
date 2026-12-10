import AWGNSixthFourRayCensus

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot Walk codeGram VectorBlock OriginData IndexedRank orthogBlocks ConnectedUnitBlock countSites)
open AwgnFieldToolkit (mul_pos mul_nonneg)

def FourRayRankTypes {V : Fin 4→Fin 3→R} {L} {O : OriginData V L}
    (C : IndexedRank V O) : Prop :=
  (C.singularCount=2 ∧ C.regularBlocks=[] ∧ ∀ b∈C.singularBlocks,b.count=2) ∨
  (C.singularCount=1 ∧ ∃ A,C.singularBlocks=[A] ∧
    ((A.count=3 ∧ ∃ B,C.regularBlocks=[B] ∧ B.count=1) ∨
     (A.count=2 ∧ ((∃ B,C.regularBlocks=[B] ∧ B.count=2) ∨
                  ∃ B D,C.regularBlocks=[B,D] ∧ B.count=1 ∧ D.count=1))))

/-- Directly normalize the actual nonacute profiles. Connected components
are preserved exactly, and the origin data enumerate all four indices. -/
theorem four_ray_component_census_from_profiles
    (X : Fin 4→Fin 3→R) (pos : ∀ i,0<dot (X i) (X i))
    (off : ∀ i j,i≠j→dot (X i) (X j)≤0)
    (disc : ¬(∀ i j, Walk (codeGram X) i j)) :
    ∃ u : Fin 4→R, (∀ i,0<u i) ∧
    ∃ (L : List (VectorBlock R 3)) (O : OriginData (fun i j=>X i j/u i) L)
      (C : IndexedRank (fun i j=>X i j/u i) O),
      O.flatten.Perm (List.finRange 4) ∧
      (∀ B∈L,ConnectedUnitBlock B) ∧ L.Pairwise orthogBlocks ∧ FourRayRankTypes C := by
  have norm i : ∃ u:R,0<u ∧ u*u=dot (X i) (X i) := by
    obtain ⟨u,u0,eu⟩ := nonnegative_real_is_square (dot (X i) (X i)) (AwgnFieldToolkit.le_of_lt (pos i))
    refine ⟨u,?_,eu⟩
    by_cases E : 0<u
    · exact E
    · have Q : u=0 := by grind only
      rw [Q] at eu
      have J := pos i
      grind only
  let u := fun i=>Classical.choose (norm i)
  have up i : 0<u i := (Classical.choose_spec (norm i)).1
  have ue i : u i*u i=dot (X i) (X i) := (Classical.choose_spec (norm i)).2
  let Y := fun i j=>X i j/u i
  have sc i : (fun j=>u i*Y i j)=X i := by
    funext j
    have J := AwgnFieldToolkit.div_mul_cancel (a:=X i j) (show u i≠0 by have P:=up i;grind only)
    dsimp [Y]
    grind only
  have dots i j : dot (X i) (X j)=(u i*u j)*dot (Y i) (Y j) := by
    rw [←sc i,←sc j,dot_scale_left_real,dot_scale_right_real]
    grind only
  have unit i : dot (Y i) (Y i)=1 := by
    have E := (ue i).trans (dots i i)
    have U := mul_pos (up i) (up i)
    by_cases a : dot (Y i) (Y i)=1
    · exact a
    · by_cases b : 0<dot (Y i) (Y i)-1
      · have N := mul_pos U b
        grind only
      · have N := mul_pos U (show 0<1-dot (Y i) (Y i) by grind only)
        grind only
  have nonac i j (ij : i≠j) : dot (Y i) (Y j)≤0 := by
    have P := off i j ij
    rw [dots] at P
    by_cases h : dot (Y i) (Y j)≤0
    · exact h
    · have X := mul_pos (mul_pos (up i) (up j)) (show 0<dot (Y i) (Y j) by grind only)
      grind only
  have edge i j (E : codeGram Y i j<0) : codeGram X i j<0 := by
    change dot (Y i) (Y j)<0 at E
    change dot (X i) (X j)<0
    rw [dots]
    have P := mul_pos (mul_pos (up i) (up j)) (show 0< -(dot (Y i) (Y j)) by grind only)
    grind only
  obtain ⟨L,hL,conn,orth,block⟩ := AwgnFieldProjection.partition_neg_components Y unit nonac
    (List.finRange 4) (List.nodup_finRange 4) (fun _ j _ _=>List.mem_finRange j)
  have len : countSites L=4 := by simpa only [List.length_finRange] using hL
  obtain ⟨O⟩ := AwgnFieldProjection.origin_data_exists Y L (fun B bm=>by
    obtain ⟨ix,_,eq⟩ := block B bm
    exact ⟨ix,eq⟩)
  have full := AwgnFieldProjection.full_index_list_perm O.flatten
    ((AwgnFieldProjection.origin_flatten_length O).trans len)
    (AwgnFieldProjection.origin_flatten_nodup O unit conn orth)
  obtain ⟨C⟩ := AwgnFieldProjection.rank_origins_exists O conn
  have connected_of_single_origin (B : VectorBlock R 3) (OB : OriginData Y [B])
      (all : OB.flatten.Perm (List.finRange 4)) (BC : ConnectedUnitBlock B) :
      ∀ i j,Walk (codeGram X) i j := by
    cases OB with
    | cons ix eq tail =>
      cases tail
      have sur (i : Fin 4) : ∃ j,ix j=i := by
        have W := all.symm.subset (List.mem_finRange i)
        have im : i∈List.ofFn ix := by simpa only [OriginData.flatten,List.append_nil] using W
        exact List.mem_ofFn.mp im
      have mapped p q (W : Walk (codeGram B.vector) p q) : Walk (codeGram X) (ix p) (ix q) := by
        induction W with
        | zero => exact Walk.zero
        | @step a b W D lt ih =>
          have strict : codeGram X (ix a) (ix b)<0 := by
            apply edge
            change dot (B.vector a) (B.vector b)<0 at lt
            rwa [eq a,eq b] at lt
          apply Walk.step ih
          · intro H
            change dot (X (ix a)) (X (ix b))<0 at strict
            rw [H] at strict
            have I := pos (ix b)
            grind only
          · exact strict
      intro i j
      obtain ⟨a,rfl⟩ := sur i
      obtain ⟨b,rfl⟩ := sur j
      exact mapped a b (BC.conn a b)
  have split (B : VectorBlock R 3) (E : L=[B]) : False := by
    apply disc
    subst L
    exact connected_of_single_origin B O full (conn B List.mem_cons_self)
  exact ⟨u,up,L,O,C,full,conn,orth,
    AwgnFieldProjection.four_ray_disconnected_component_census C len orth (fun B bm=>(conn B bm).nonempty) split⟩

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
