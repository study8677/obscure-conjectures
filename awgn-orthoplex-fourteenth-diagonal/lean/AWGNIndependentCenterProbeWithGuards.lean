import AWGNIndependentOrthogonalCons
import AWGNPhysicalDoubleHistoryGuardFamilyCalibrated

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)

set_option maxHeartbeats 2500000 in
theorem independent_center_probe_with_guards {a b d : Nat} (q : Fin d→R)
    (EF : Fin a→Fin d→R) (G : Fin b→Fin d→R)
    (DInd : CoordinateIndependent (Fin.cases q G)) (efI : CoordinateIndependent EF)
    (efq : ∀ j,dot (EF j) q=0) (efD : ∀ i j,dot (EF i) (G j)=0) :
    CoordinateIndependent (joinVectors (Fin.cases q EF) G) := by
  let BB : Fin (a+1)→Fin d→R := Fin.cases q EF
  let head := joinVectors BB G
  let base := joinVectors (Fin.cases q G) EF
  have bI : CoordinateIndependent base := AwgnFieldProjection.independent_orthogonal_join _ _ DInd efI
    (fun i j=>Fin.cases (motive:=fun i=>dot (Fin.cases q G i) (EF j)=0)
      ((dot_comm _ _).trans (efq j)) (fun u=>(dot_comm _ _).trans (efD j u)) i)
  intro w hw u
  let B0 : Fin (b+1)→R := Fin.cases (w (Fin.castAdd b (0:Fin (a+1)))) (fun j=>w (Fin.natAdd (a+1) j))
  let B1 : Fin a→R := fun j=>w (Fin.castAdd b j.succ)
  let C := Fin.addCases (motive:=fun _=>R) B0 B1
  have C0 j : coordinates base C j=0 := by
    have h : coordinates head w j=0 := hw j
    have l := AwgnFieldProjection.join_coordinates (Fin.cases q G) EF C j
    have r := AwgnFieldProjection.join_coordinates BB G w j
    change coordinates base C j=_ at l
    change coordinates head w j=_ at r
    rw [l]
    rw [r] at h
    have LC : (fun k=>C (Fin.castAdd a k))=B0 := funext (fun i=>Fin.addCases_left i)
    have RC : (fun k=>C (Fin.natAdd (b+1) k))=B1 := funext (fun i=>Fin.addCases_right i)
    rw [LC,RC]
    have ec : coordinates (Fin.cases q G) B0 j=
        w (Fin.castAdd b (0:Fin (a+1)))*q j+coordinates G (fun k=>w (Fin.natAdd (a+1) k)) j := by
      change finSum _=_
      rw [AwgnFieldProjection.finSum_succ]
      rfl
    have eb : coordinates BB (fun k=>w (Fin.castAdd b k)) j=
        w (Fin.castAdd b (0:Fin (a+1)))*q j+coordinates EF B1 j := by
      change finSum _=_
      rw [AwgnFieldProjection.finSum_succ]
      rfl
    rw [ec]
    rw [eb] at h
    let u0 := w (Fin.castAdd b (0:Fin (a+1)))*q j
    let u1 := coordinates EF B1 j
    let u2 := coordinates G (fun k=>w (Fin.natAdd (a+1) k)) j
    change u0+u2+u1=0
    change u0+u1+u2=0 at h
    grind only
  have Czero := bI C C0
  refine Fin.addCases (motive:=fun u=>w u=0) ?_ ?_ u
  · intro j
    refine Fin.cases (motive:=fun j=>w (Fin.castAdd b j)=0) ?_ ?_ j
    · exact Czero (Fin.castAdd a (0:Fin (b+1)))
    · intro k
      simpa only [C,B1,Fin.addCases_right] using Czero (Fin.natAdd (b+1) k)
  · intro k
    simpa only [C,B0,Fin.addCases_left,Fin.cases_succ] using Czero (Fin.castAdd a k.succ)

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
