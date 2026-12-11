import AWGNCodimTwoThreeDivergenceRoutes
import AWGNAnyOrthogonalThreeFamilyFullSpanSix

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent)

set_option maxHeartbeats 7000000 in
theorem rank_four_positive_triple_polar_zero_six {n : Nat}
    (W : Fin n→Fin (n+6)→R) (E : Fin 4→Fin (n+6)→R)
    (wi : CoordinateIndependent W) (ei : CoordinateIndependent E) (we : ∀ i j,dot (W i) (E j)=0)
    (V : Fin 3→Fin (n+6)→R)
    (vw : ∀ i j,dot (W j) (V i)=0) (ve : ∀ i j,dot (E j) (V i)=0)
    (vn : ∀ i,∃ j,V i j≠0) (vo : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (pos : PositiveTripleCancellation (V 0) (V 1) (V 2)) :
    ∀ x : Fin (n+6)→R, (∀ i,dot (W i) x=0)→(∀ i,dot (E i) x=0)→
      (∀ i,dot (V i) x≤0)→x=(fun _=>0) := by
  obtain ⟨a,b,c,ap,bp,cp,rel⟩ := pos
  let w : Fin 3→R := Fin.cases a (Fin.cases b (fun _=>c))
  have wp i : 0<w i := Fin.cases (motive:=fun j=>0<w j) ap (Fin.cases (motive:=fun j=>0<w j.succ) bp (fun _=>cp)) i
  have wz : coordinates V w=(fun _=>0) := by
    funext j
    rw [awgn_coordinates_three]
    exact rel j
  have r j : V 0 j+(b/a)*V 1 j+(c/a)*V 2 j=0 := by
    have J := awgn_normalize_quad a b c 0 (V 0 j) (V 1 j) (V 2 j) 0 ap
      (by simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using rel j)
    simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using J
  let H : Fin 2→Fin (n+6)→R := Fin.cases (V 1) (fun _=>V 2)
  have hi : CoordinateIndependent H :=
    positive_nonacute_triple_independent_pair (V 0) (V 1) (V 2) (vn 0) (vn 1) (vn 2)
      (vo 1 2 (by decide)) (vo 1 0 (by decide)) (vo 2 0 (by decide)) _ _ r
  have wh i j : dot (W i) (H j)=0 := Fin.cases (motive:=fun j=>dot (W i) (H j)=0) (vw 1 i) (fun _=>vw 2 i) j
  have eh i j : dot (E i) (H j)=0 := Fin.cases (motive:=fun j=>dot (E i) (H j)=0) (ve 1 i) (fun _=>ve 2 i) j
  intro x xw xe xs
  have q := positive_dependency_polar_is_orthogonal V w wp wz x xs
  exact any_orthogonal_three_family_full_span_six (by decide : 4+2=6) W E H wi ei hi we wh eh x xw xe
    (fun j=>Fin.cases (motive:=fun j=>dot (H j) x=0) (q 1) (fun _=>q 2) j)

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
