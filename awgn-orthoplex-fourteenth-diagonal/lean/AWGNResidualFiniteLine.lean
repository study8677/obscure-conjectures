import AWGNSingletonMixedNormalPlane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm)

theorem opposite_polar_common_line {n k : Nat}
    (e q v : Fin (n+3)→R) (z : Fin k→Fin (n+3)→R) (c : R) (cp : 0<c)
    (eh : ∀ i : Fin n,e (Fin.castAdd 3 i)=0) (ep : 0<dot e e)
    (qh : InCommonNormalPlane e q) (qp : 0<dot q q)
    (zh : ∀ i,InCommonNormalPlane e (z i))
    (v_eq : ∀ j,v j= -(c*q j))
    (qz : ∀ i,dot q (z i)≤0) (vz : ∀ i,dot v (z i)≤0) :
    (∀ i,dot q (z i)=0) ∧
    ∃ x : Fin k→R, ∀ i j,dot (z i) (z j)=x i*x j := by
  have N : v=(fun j=> (-c)*q j) := by
    funext j
    rw [v_eq]
    grind only
  have q0 i : dot q (z i)=0 := by
    have A := qz i
    have B := vz i
    rw [N,dot_scale_left_real] at B
    by_cases p : dot q (z i)=0
    · exact p
    · have D := AwgnFieldToolkit.mul_pos cp (show 0< -(dot q (z i)) by grind only)
      grind only
  refine ⟨q0,?_⟩
  obtain ⟨Q,H⟩ := compress_fixed_common_normal_plane e eh ep
  obtain ⟨Rr,J⟩ := exact_hyperplane_compression (Q q) (by rw [H _ _ qh qh];exact qp)
  refine ⟨fun i=>Rr (Q (z i)) 0,fun i j=>?_⟩
  have V := J (Q (z i)) (Q (z j)) (by rw [H _ _ qh (zh i)];exact q0 i)
    (by rw [H _ _ qh (zh j)];exact q0 j)
  rw [H _ _ (zh i) (zh j)] at V
  unfold dot at V
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at V
  exact V.symm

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
