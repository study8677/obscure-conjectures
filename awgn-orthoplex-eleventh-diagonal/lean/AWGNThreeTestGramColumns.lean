import AWGNSharedDifferenceNormalizer
import AWGNCommonPlaneTwoPolarBoundary

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm basisVec coordinates CoordinateIndependent)

def threeScoreTests {d : Nat} (e p q : Fin d→R) : Fin 3→Fin d→R :=
  Fin.cases e (Fin.cases p (fun _=>q))

noncomputable def referenceScore {d : Nat} (E : Fin 3→Fin d→R) (x : Fin d→R) : Fin 3→R :=
  fun i=>dot (E i) x

/-- First test is normalized along the pair's axis. The two other
columns form the independent polar 2×2 Gram block. -/
theorem independent_three_test_columns {d : Nat} (e p q : Fin d→R)
    (ep : dot e p=0) (eq : dot e q=0)
    (det : 0<dot p p*dot q q-dot p q*dot p q) :
    CoordinateIndependent (Fin.cases (basisVec 0 : Fin 3→R)
      (fun (i : Fin 2)=>referenceScore (threeScoreTests e p q) (Fin.cases p (fun _ : Fin 1=>q) i))) := by
  intro c hc i
  have at0 := hc 0
  have at1 := hc 1
  have at2 := hc 2
  unfold coordinates at at0 at1 at2
  simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at at0 at1 at2
  change c 0*basisVec 0 (0:Fin 3)+(c 1*dot e p+c 2*dot e q)=0 at at0
  change c 0*basisVec 0 (1:Fin 3)+(c 1*dot p p+c 2*dot p q)=0 at at1
  change c 0*basisVec 0 (2:Fin 3)+(c 1*dot q p+c 2*dot q q)=0 at at2
  simp only [basisVec,ite_true,ep,eq,AwgnFieldToolkit.mul_zero,
    AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.mul_one] at at0
  have v1 : (basisVec (0:Fin 3) 1 : R)=0 := by simp [basisVec]
  have v2 : (basisVec (0:Fin 3) 2 : R)=0 := by simp [basisVec]
  rw [v1,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_add] at at1
  rw [v2,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_add,dot_comm q p] at at2
  let D := dot p p*dot q q-dot p q*dot p q
  have row1 : c 1*D=0 := by dsimp [D];grind only
  have row2 : c 2*D=0 := by dsimp [D];grind only
  have cancel (x : R) (h : x*D=0) : x=0 := by
    by_cases xz : x=0
    · exact xz
    · by_cases p : 0<x
      · have P := AwgnFieldToolkit.mul_pos p det;grind only
      · have P := AwgnFieldToolkit.mul_pos (show 0< -x by grind only) det;grind only
  refine Fin.cases at0 (fun i=>?_ ) i
  refine Fin.cases (cancel _ row1) (fun j=>?_) i
  have E : j.succ.succ=(2:Fin 3) := Fin.ext (by change j.val+1+1=2;have h:=j.isLt;omega)
  rw [E]
  exact cancel _ row2

theorem three_test_interior_relation {d : Nat} (e p q v : Fin d→R)
    (a b : R) (H : ∀ j,v j= -(a*p j+b*q j)) :
    ∀ j : Fin 3,
      a*referenceScore (threeScoreTests e p q) p j+
      b*referenceScore (threeScoreTests e p q) q j= -(referenceScore (threeScoreTests e p q) v j) := by
  intro j
  have E : v=(fun j=>(-a)*p j+(-b)*q j) := by
    funext j
    have zz := H j
    grind only
  unfold referenceScore
  rw [E,AwgnFieldProjection.dot_add_right,dot_scale_right_real,dot_scale_right_real]
  grind only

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
