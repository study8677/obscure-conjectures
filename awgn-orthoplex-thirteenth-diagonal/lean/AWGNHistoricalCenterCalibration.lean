import AWGNManyAtomRetunedRooms
import AWGNMovingManyAtomCorrection
import AWGNCenteredSimplexCalibration
import AWGNThreeBlockEntryRateAssembly

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

noncomputable def centerHistoricalCal {a h : Nat} (α : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R) :
    Nat→Fin h→Fin a→R :=
  fun t j i=>D t j i-(finSum (D t j))*α t i

set_option maxHeartbeats 8000000 in
theorem center_historical_cal_preserves_limits {a h d : Nat}
    (A : Nat→Fin a→Fin d→R) (α : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R)
    (g κ : Nat→R) (gp : ∀ t,0<g t) (κp : ∀ t,0<κ t)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (gap : RealConverges (fun t=>g t/κ t) 0)
    (room : ∀ j i,∃ C:R,0≤C ∧ ∃ N,∀ t,N≤t→realAbs (D t j i/(g t*α t i))≤C)
    (x : Fin d→R) (E : Fin h→Fin d→R)
    (mA : ∀ j,RealConverges (fun t=>κ t*coordinates (A t) (α t) j) (x j))
    (eL : ∀ i j,RealConverges (fun t=>coordinates (A t) (D t i) j) (E i j)) :
    let C := centerHistoricalCal α D
    (∀ t j,finSum (C t j)=0) ∧
    (∀ j i,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (C t j i/(κ t*α t i))≤M) ∧
    (∀ i j,RealConverges (fun t=>coordinates (A t) (C t i) j) (E i j)) := by
  intro C
  have fine := many_atom_signed_room_refine D g κ α gp κp ap gap room
  have S j : RealConverges (fun t=>finSum (D t j)/κ t) 0 := by
    have ap1 t i : α t i≤1 := by
      have H := finite_sum_entry_le (α t) (fun j=>le_of_lt (ap _ _)) i
      rw [am] at H
      exact H
    have piece i : RealConverges (fun t=>D t j i/κ t) 0 := by
      have eq t : D t j i/κ t=(D t j i/(κ t*α t i))*α t i := by
        have pp := mul_pos (κp t) (ap t i)
        have W := div_mul_cancel (a:=D t j i) (show κ t*α t i≠0 by grind only)
        have V := div_mul_cancel (a:=(1:R)) (show κ t≠0 by have h:=κp t;grind only)
        have Q := congrArg (fun x:R=>x*(1/κ t)) W
        grind only
      have bnd : ∃ N,∀ t,N≤t→realAbs (α t i)≤1 := by
        refine ⟨0,fun t _=>?_⟩
        have zz:=ap t i
        have E : realAbs (α t i)=α t i := by unfold realAbs; simp only [le_of_lt zz,ite_true]
        rw [E]
        exact ap1 t i
      simpa only [eq] using vanishing_times_eventually_abs_bounded _ _ 1 (by grind only) (fine j i).1 bnd
    have L := limit_finSum _ (fun _=>0) piece
    rw [AwgnFieldProjection.finSum_zero] at L
    have eq t : finSum (fun i=>D t j i/κ t)=finSum (D t j)/κ t := by
      have e : (fun i=>D t j i/κ t)=(fun i=>(1/κ t)*D t j i) := by funext i;grind only
      rw [e,AwgnFieldProjection.finSum_scale]
      grind only
    simpa only [eq] using L
  refine ⟨?_,?_,?_⟩
  · intro t j
    have eq : C t j=(fun i=>D t j i+(-(finSum (D t j)))*α t i) := by
      funext i
      change D t j i-finSum (D t j)*α t i=_
      grind only
    rw [eq,AwgnFieldProjection.finSum_add,AwgnFieldProjection.finSum_scale,am]
    grind only
  · intro j i
    have eq t : C t j i/(κ t*α t i)=D t j i/(κ t*α t i)+ -(finSum (D t j)/κ t) := by
      change (D t j i-finSum (D t j)*α t i)/(κ t*α t i)=_
      have pp:=mul_pos (κp t) (ap t i)
      have A:=div_mul_cancel (a:=C t j i) (show κ t*α t i≠0 by grind only)
      have W:=div_mul_cancel (a:=D t j i) (show κ t*α t i≠0 by grind only)
      have V:=div_mul_cancel (a:=finSum (D t j)) (show κ t≠0 by have h:=κp t;grind only)
      have T:=div_mul_cancel (a:=(1:R)) (show κ t*α t i≠0 by grind only)
      change (D t j i-finSum (D t j)*α t i)/(κ t*α t i)*(κ t*α t i)=_ at A
      change _=D t j i-finSum (D t j)*α t i at A
      have h := congrArg (fun x:R=>x*(1/(κ t*α t i))) A
      grind only
    have LL : RealConverges (fun t=>C t j i/(κ t*α t i)) 0 := by
      have aux := limit_add _ _ _ _ (fine j i).1 (limit_neg _ _ (S j))
      simpa only [eq,show (0:R)+ -0=0 by grind only] using aux
    obtain ⟨N,hn⟩ := LL 1 (by grind only)
    refine ⟨1,by grind only,N,fun t ht=>?_⟩
    have h := hn t ht
    change (C t j i/(κ t*α t i)-0<1 ∧ 0-C t j i/(κ t*α t i)<1) at h
    unfold realAbs
    split <;> grind only
  · intro i j
    have eq t : coordinates (A t) (C t i) j=
        coordinates (A t) (D t i) j + -(finSum (D t i)/κ t*(κ t*coordinates (A t) (α t) j)) := by
      unfold coordinates
      have e : (fun k=>C t i k*A t k j)=(fun k=>D t i k*A t k j+ (-(finSum (D t i)))*(α t k*A t k j)) := by
        funext k
        change (D t i k-finSum (D t i)*α t k)*A t k j=_
        grind only
      rw [e,AwgnFieldProjection.finSum_add,AwgnFieldProjection.finSum_scale]
      have H:=div_mul_cancel (a:=finSum (D t i)) (show κ t≠0 by have H:=κp t;grind only)
      grind only
    have L := limit_mul _ _ _ _ (S i) (mA j)
    have N := limit_add _ _ _ _ (eL i j) (limit_neg _ _ L)
    simpa only [eq,AwgnFieldToolkit.zero_mul,show -(0:R)=0 by grind only,AwgnFieldToolkit.add_zero] using N

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
