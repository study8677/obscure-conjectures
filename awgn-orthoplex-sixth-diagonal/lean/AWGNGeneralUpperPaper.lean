import AWGNGeneralUpperScale
import AWGNPaperTransferInterface

namespace AwgnCompletion
local notation "R" => RatCompletion

def EventuallyAtMostAtInfinity (f : R→R) (c : R) : Prop :=
  ∀ ε:R,0<ε→∃ A:R,0<A ∧ ∀ s:R,A≤s→f s<c+ε

theorem paper_soft_upper_every_gap (k g : Nat) (hk : 3≤k) (g1 : 1≤g)
    (ρ : R) (hρ : @IsPackingCorrelation ((k+k)+g) (k+g) ρ)
    (V : R→R) (hV : IsPaperSoftMinimum k g ρ V) :
    EventuallyAtMostAtInfinity V (4*((k:R)*(k:R)-(k:R))) := by
  have rho := paper_orthoplex_packing_unique k g (by omega) ρ hρ
  subst ρ
  intro ε hε
  obtain ⟨A,hA,H⟩ := square_free_upper_uniform_budget_general k g g1 (ε/2) (by grind)
  let n : R := ((k+g:Nat):R)
  let T : R := 4*A/n
  have n0 : 0<n := by
    have J : (1:R)≤((k+g:Nat):R) := nat_real_le (m:=1) (n:=k+g) (by omega)
    dsimp [n];grind
  have T0 : 0<T := by
    have J := AwgnFieldToolkit.mul_pos (show 0<4*A by grind) (inverse_positive_of_positive n n0)
    dsimp [T];grind
  have Tn : T*n=4*A := AwgnFieldToolkit.div_mul_cancel (by grind)
  refine ⟨T,T0,fun s hs=>?_⟩
  have W := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hs (AwgnFieldToolkit.le_of_lt n0)
  rw [Tn] at W
  have scale : A≤n*s/4 := by grind
  obtain ⟨Y,hY,TY⟩ := H (n*s/4) scale
  have P := (hV s (by grind)).1 Y hY
  rw [centered_paper_energy_is_ordered_energy] at P
  change V s≤orderedTangentEnergy realExp (n*s/4) Y at P
  grind

theorem paper_error_upper_every_gap_of_transfer (k g : Nat) (hk : 3≤k) (g1 : 1≤g)
    (ρ : R) (hρ : @IsPackingCorrelation ((k+k)+g) (k+g) ρ)
    (V normalizedML : R→R) (hV : IsPaperSoftMinimum k g ρ V)
    (publishedTransfer : LimitAtPositiveInfinity (fun γ=>normalizedML γ-V γ) 0) :
    EventuallyAtMostAtInfinity normalizedML (4*((k:R)*(k:R)-(k:R))) := by
  intro ε hε
  obtain ⟨A,hA,H⟩ := paper_soft_upper_every_gap k g hk g1 ρ hρ V hV (ε/2) (by grind)
  obtain ⟨B,hB,J⟩ := publishedTransfer (ε/2) (by grind)
  refine ⟨A+B,by grind,fun t ht=>?_⟩
  have I := H t (by grind)
  have K := (J t (by grind)).1
  dsimp only at K
  grind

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
