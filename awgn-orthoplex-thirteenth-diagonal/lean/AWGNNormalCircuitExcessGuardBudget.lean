import AWGNNormalCodimThreeCircuitPolarZero
import AWGNFinitePositiveCircuitReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)

set_option maxHeartbeats 8500000 in
theorem normal_circuit_spare_independent_rows_budget {n d a b : Nat}
    (W : Fin n→Fin (n+d)→R) (WI : CoordinateIndependent W)
    (X : Fin (a+1)→Fin (n+d)→R) (Xn : ∀ i j,dot (W j) (X i)=0)
    (c : Fin (a+1)→R) (cp : ∀ i,0<c i) (cz : coordinates X c=(fun _=>0))
    (xb : CoordinateIndependent (fun j=>X (omitFamilyIndex (0:Fin (a+1)) j)))
    (Y : Fin b→Fin (n+d)→R) (YN : ∀ i j,dot (W j) (Y i)=0)
    (yi : CoordinateIndependent Y) (xy : ∀ i j,dot (X i) (Y j)≤0) :
    a+b≤d := by
  let E := fun j=>X (omitFamilyIndex (0:Fin (a+1)) j)
  have eY i j : dot (E i) (Y j)=0 := positive_dependency_polar_is_orthogonal X c cp cz (Y j)
    (fun i=>xy i j) (omitFamilyIndex (0:Fin (a+1)) i)
  let J := joinVectors E Y
  have ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ xb yi eY
  have jn i j : dot (W j) (J i)=0 := Fin.addCases (motive:=fun i=>dot (W j) (J i)=0)
    (fun i=>by simpa only [J,joinVectors,Fin.addCases_left,E] using Xn (omitFamilyIndex (0:Fin (a+1)) i) j)
    (fun i=>by simpa only [J,joinVectors,Fin.addCases_right] using YN i j) i
  obtain ⟨Q,_,I⟩ := fixed_normal_subspace_dot_compression W WI
  exact AwgnFieldProjection.ambient_dimension_bound _ (I J jn ji)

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
