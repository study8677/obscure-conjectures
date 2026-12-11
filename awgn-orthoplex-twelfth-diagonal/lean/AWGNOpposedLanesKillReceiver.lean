import AWGNFourNonacuteNormalRays
import AWGNIndependentOrthogonalCons

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent joinVectors)

theorem opposed_lanes_kill_normal_receiver {n : Nat}
    (W : Fin n→Fin (n+2)→R) (Wi : CoordinateIndependent W)
    (a b c d y : Fin (n+2)→R)
    (an : ∀ i,dot (W i) a=0) (cn : ∀ i,dot (W i) c=0)
    (ap : 0<dot a a) (cp : 0<dot c c) (ac : dot a c=0)
    (ab : OpposedNormalRays a b) (cd : OpposedNormalRays c d)
    (yn : ∀ i,dot (W i) y=0)
    (ya : dot y a≤0) (yb : dot y b≤0) (yc : dot y c≤0) (yd : dot y d≤0) :
    y=(fun _=>0) := by
  obtain ⟨u,up,ub⟩ := ab
  obtain ⟨v,vp,vd⟩ := cd
  have ay := pair_opposite_polar_zero y a b u up ub ya yb
  have cy := pair_opposite_polar_zero y c d v vp vd yc yd
  let E : Fin 2→Fin (n+2)→R := Fin.cases a (fun _ : Fin 1=>c)
  have ind : CoordinateIndependent E := independent_orthogonal_cons a _ ap
    (one_row_independent_of_positive c cp) (fun _=>ac)
  have en i j : dot (W i) (E j)=0 := Fin.cases (motive:=fun j=>dot (W i) (E j)=0)
    (an i) (fun _=>cn i) j
  let Hd := joinVectors W E
  have hi : CoordinateIndependent Hd := AwgnFieldProjection.independent_orthogonal_join W E Wi ind en
  have yh i : dot (Hd i) y=0 :=
    Fin.addCases (motive:=fun i=>dot (Hd i) y=0)
      (fun j=>by simpa only [Hd,joinVectors,Fin.addCases_left] using yn j)
      (fun j=>by
        have U : dot (E j) y=0 := Fin.cases (motive:=fun j=>dot (E j) y=0) ay (fun _=>cy) j
        simpa only [Hd,joinVectors,Fin.addCases_right] using U) i
  obtain ⟨_,D,_⟩ := fixed_normal_subspace_dot_compression (d:=0) Hd hi
  have H := D y y yh
  unfold dot at H
  rw [AwgnFieldProjection.finSum_zero_size] at H
  exact funext (AwgnFieldProjection.dot_self_eq_zero y H.symm)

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
