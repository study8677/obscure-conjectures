import AWGNWeightedCrossNormalizedFinish

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_scale)

noncomputable def receiverRestriction {n : Nat} (β : Fin n→R) (i : Fin n) (j : Fin n) : R := by
  classical
  exact if j=i then β j else 0

theorem receiver_restriction_range {n : Nat} (β : Fin n→R) (i j : Fin n) (h : 0≤β j) :
    0≤receiverRestriction β i j ∧ receiverRestriction β i j≤β j := by
  unfold receiverRestriction
  split <;> grind only

theorem receiver_restriction_coordinates {n d : Nat}
    (X : Fin n→Fin d→R) (β : Fin n→R) (i : Fin n) :
    coordinates X (receiverRestriction β i)=fun j=>β i*X i j := by
  classical
  funext j
  unfold coordinates
  have E : (fun k=>receiverRestriction β i k*X k j)=(fun k=>if k=i then β i*X i j else 0) := by
    funext k
    by_cases K : k=i
    · subst k; simp [receiverRestriction]
    · simp [receiverRestriction,K,AwgnFieldToolkit.zero_mul]
  rw [E,AwgnFieldProjection.finSum_single]

theorem receiver_gap_dominated_by_group {n d : Nat} (X : Fin d→R) (Y : Fin n→Fin d→R)
    (β : Fin n→R) (i : Fin n) (K : R)
    (h0 : ∀ j,0≤β j) (hm : finSum β=1) (cap : ∀ j,dot X (Y j)≤K) :
    β i*(K-dot X (Y i))≤K-dot X (coordinates Y β) := by
  have V := finite_sum_entry_le (fun j=>β j*(K-dot X (Y j)))
    (fun j=>AwgnFieldToolkit.mul_nonneg (h0 j) (by have H:=cap j;grind only)) i
  have E : (fun j=>β j*(K-dot X (Y j)))=(fun j=>K*β j-β j*dot X (Y j)) := by
    funext j;grind only
  rw [E,AwgnFieldProjection.finSum_sub,finSum_scale,hm,←AwgnFieldProjection.dot_coordinates] at V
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
