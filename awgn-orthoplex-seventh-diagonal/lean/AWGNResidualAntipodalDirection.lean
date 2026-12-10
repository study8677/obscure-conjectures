import AWGNSingletonMixedLimitSelector

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_sub)
open AwgnFieldToolkit (mul_pos)

theorem degenerate_nonacute_nonzero_is_antipodal {d : Nat}
    (q v : Fin d→R) (qp : 0<dot q q) (vp : 0<dot v v)
    (pq : dot v q≤0) (nonpos : dot q q*dot v v-dot q v*dot q v≤0) :
    ∃ c:R,0<c ∧ ∀ j,v j= -(c*q j) := by
  let a := dot q v/dot q q
  let r := fun j=>v j-a*q j
  have aq : a*dot q q=dot q v := AwgnFieldToolkit.div_mul_cancel (by grind only)
  have qr : dot q r=0 := by
    unfold r
    rw [dot_sub,dot_scale_right_real,aq]
    grind only
  have rr : dot r r=dot v v-a*dot q v := by
    rw [dot_comm r]
    change dot r (fun j=>v j-a*q j)=_
    rw [dot_sub,dot_scale_right_real,dot_comm r q,qr,AwgnFieldToolkit.mul_zero,dot_comm r v]
    unfold r
    rw [dot_sub,dot_scale_right_real,dot_comm v q]
    grind only
  have Rnon := AwgnFieldProjection.dot_self_nonneg r
  have Rzero : dot r r=0 := by
    by_cases H : dot r r=0
    · exact H
    · have P := mul_pos qp (show 0<dot r r by grind only)
      have E : dot q q*(dot v v-a*dot q v)=dot q q*dot v v-dot q v*dot q v := by
        calc
          _=dot q q*dot v v-(a*dot q q)*dot q v := by grind only
          _=_ := by rw [aq]
      rw [rr,E] at P
      grind only
  have V := AwgnFieldProjection.dot_self_eq_zero r Rzero
  have al : a<0 := by
    have B := dot_comm q v
    have le : dot q v≤0 := by rwa [B]
    by_cases H : a<0
    · exact H
    · by_cases az : a=0
      · have Z : v=fun _=>0 := by
          funext j
          have P := V j
          change v j-a*q j=0 at P
          rw [az,AwgnFieldToolkit.zero_mul] at P
          grind only
        rw [Z,AwgnFieldProjection.dot_zero_right] at vp
        grind only
      · have P := mul_pos (show 0<a by grind only) qp
        grind only
  refine ⟨-a,by grind only,fun j=>?_⟩
  have J := V j
  change v j-a*q j=0 at J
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
