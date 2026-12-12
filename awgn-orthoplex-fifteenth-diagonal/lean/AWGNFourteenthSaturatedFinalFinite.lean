import Lean

namespace AwgnCompletion

private def UnsaturatedFinal (h q b : Nat) : Prop :=
  7≤h ∧
  h≤10 ∧
  2≤q ∧
  2*q+b≤h ∧
  h≤q+7 ∧
  ¬(h≤8 ∧ q=2 ∧ b=0) ∧
  ¬(h=q+6 ∧ b=0) ∧
  ¬(h=7 ∧ q=2 ∧ b=1) ∧
  ¬(h=7 ∧ q=2 ∧ b=2) ∧
  ¬(h=7 ∧ q=2 ∧ b=3) ∧
  ¬(h=7 ∧ q=3 ∧ b=0) ∧
  ¬(h=7 ∧ q=3 ∧ b=1) ∧
  ¬(h=8 ∧ q=2 ∧ b=1) ∧
  ¬(h=8 ∧ q=2 ∧ b=2) ∧
  ¬(h=8 ∧ q=2 ∧ b=3) ∧
  ¬(h=8 ∧ q=2 ∧ b=4) ∧
  ¬(h=8 ∧ q=3 ∧ b=0) ∧
  ¬(h=8 ∧ q=3 ∧ b=1) ∧
  ¬(h=8 ∧ q=3 ∧ b=2) ∧
  ¬(h=8 ∧ q=4 ∧ b=0) ∧
  ¬(h=9 ∧ q=4 ∧ b=0) ∧
  ¬(h=9 ∧ q=4 ∧ b=1) ∧
  ¬(h=9 ∧ q=3 ∧ b=1) ∧
  ¬(h=9 ∧ q=3 ∧ b=2) ∧
  ¬(h=9 ∧ q=3 ∧ b=3) ∧
  ¬(h=10 ∧ q=4 ∧ b=1) ∧
  ¬(h=10 ∧ q=4 ∧ b=2) ∧
  ¬(h=10 ∧ q=5 ∧ b=0) ∧ h≠q+7

set_option synthInstance.maxSize 512 in
set_option maxRecDepth 4096 in
private instance (h q b : Nat) : Decidable (UnsaturatedFinal h q b) := by
  unfold UnsaturatedFinal
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem unsaturated_final_census : ∀ (h : Fin 11) (q : Fin 6) (b : Fin 8), ¬UnsaturatedFinal h.val q.val b.val := by
  decide

private theorem final_bounds (h q b : Nat) (hl : h≤10) (qm : 2≤q) (bc : 2*q+b≤h) : q<6 ∧ b<8 := by omega

theorem fourteenth_final_height_saturated (h q b : Nat)
    (lo : 7≤h) (hi : h≤10) (qm : 2≤q) (bc : 2*q+b≤h) (hc : h≤q+7)
    (easy : ¬(h≤8 ∧ q=2 ∧ b=0)) (pure : ¬(h=q+6 ∧ b=0))
    (n1 : ¬(h=7 ∧ q=2 ∧ b=1)) (n2 : ¬(h=7 ∧ q=2 ∧ b=2))
    (n3 : ¬(h=7 ∧ q=2 ∧ b=3)) (n4 : ¬(h=7 ∧ q=3 ∧ b=0)) (n5 : ¬(h=7 ∧ q=3 ∧ b=1))
    (n6 : ¬(h=8 ∧ q=2 ∧ b=1)) (n7 : ¬(h=8 ∧ q=2 ∧ b=2))
    (n8 : ¬(h=8 ∧ q=2 ∧ b=3)) (n9 : ¬(h=8 ∧ q=2 ∧ b=4))
    (n10 : ¬(h=8 ∧ q=3 ∧ b=0)) (n11 : ¬(h=8 ∧ q=3 ∧ b=1)) (n12 : ¬(h=8 ∧ q=3 ∧ b=2))
    (n13 : ¬(h=8 ∧ q=4 ∧ b=0)) (n14 : ¬(h=9 ∧ q=4 ∧ b=0)) (n15 : ¬(h=9 ∧ q=4 ∧ b=1))
    (n16 : ¬(h=9 ∧ q=3 ∧ b=1)) (n17 : ¬(h=9 ∧ q=3 ∧ b=2)) (n18 : ¬(h=9 ∧ q=3 ∧ b=3))
    (n19 : ¬(h=10 ∧ q=4 ∧ b=1)) (n20 : ¬(h=10 ∧ q=4 ∧ b=2)) (n21 : ¬(h=10 ∧ q=5 ∧ b=0)) :
    h=q+7 := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨qlt,blt⟩ := final_bounds h q b hi qm bc
  exact unsaturated_final_census ⟨h,Nat.lt_succ_of_le hi⟩ ⟨q,qlt⟩ ⟨b,blt⟩ ⟨lo,hi,qm,bc,hc,easy,pure,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,n14,n15,n16,n17,n18,n19,n20,n21,ne⟩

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
