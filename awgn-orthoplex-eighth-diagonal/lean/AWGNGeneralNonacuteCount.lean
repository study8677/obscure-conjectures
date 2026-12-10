import AWGNRegularPairOrigin

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot countSites)

theorem nonacute_nonzero_count_general {m d : Nat}
    (X : Fin m→Fin d→R) (pos : ∀ i,0<dot (X i) (X i))
    (off : ∀ i j,i≠j→dot (X i) (X j)≤0) : m≤2*d := by
  have norm i : ∃ u:R,0<u ∧ u*u=dot (X i) (X i) := by
    obtain ⟨u,up,he⟩ := nonnegative_real_is_square (dot (X i) (X i))
      (AwgnFieldToolkit.le_of_lt (pos i))
    refine ⟨u,?_,he⟩
    by_cases z : 0<u
    · exact z
    · have E : u=0 := by grind only
      rw [E] at he
      have P := pos i
      grind only
  let u := fun i=>Classical.choose (norm i)
  have up i : 0<u i := (Classical.choose_spec (norm i)).1
  have un i : u i*u i=dot (X i) (X i) := (Classical.choose_spec (norm i)).2
  let Y := fun i j=>X i j/u i
  have eq i : (fun j=>u i*Y i j)=X i := by
    funext j
    have D := AwgnFieldToolkit.div_mul_cancel (a:=X i j) (show u i≠0 by have h:=up i;grind only)
    dsimp [Y]
    grind only
  have prod i j : dot (X i) (X j)=(u i*u j)*dot (Y i) (Y j) := by
    rw [←eq i,←eq j,dot_scale_left_real,dot_scale_right_real]
    grind only
  have unit i : dot (Y i) (Y i)=1 := by
    have D := (un i).trans (prod i i)
    have U := AwgnFieldToolkit.mul_pos (up i) (up i)
    by_cases H : dot (Y i) (Y i)=1
    · exact H
    · by_cases G : 0<dot (Y i) (Y i)-1
      · have K := AwgnFieldToolkit.mul_pos U G
        grind only
      · have K := AwgnFieldToolkit.mul_pos U (show 0<1-dot (Y i) (Y i) by grind only)
        grind only
  have nonac i j (ij : i≠j) : dot (Y i) (Y j)≤0 := by
    by_cases H : dot (Y i) (Y j)≤0
    · exact H
    · have M := AwgnFieldToolkit.mul_pos (AwgnFieldToolkit.mul_pos (up i) (up j)) (show 0<dot (Y i) (Y j) by grind only)
      rw [←prod] at M
      have J := off i j ij
      grind only
  obtain ⟨L,O,hPerm,hConn,ho⟩ := AwgnFieldProjection.unrestricted_components Y unit nonac
  obtain ⟨C⟩ := AwgnFieldProjection.rank_origins_exists O hConn
  have cnt := hPerm.length_eq
  rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at cnt
  obtain ⟨size,rank,ki,_⟩ := C.kept_summary
  have bd := AwgnFieldProjection.pairwise_orthogonal_blocks_dimension C.keptBlocks ki (C.kept_orthogonal ho)
  omega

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
