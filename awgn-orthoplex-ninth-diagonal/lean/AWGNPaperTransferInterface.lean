import AWGNOrthoplexPacking

namespace AwgnCompletion
open AwgnFieldProjection (finSum dot)
local notation "R" => RatCompletion

/-- The order characterization of the optimum in the paper's Eq. (6). -/
def IsPackingCorrelation {m d : Nat} (ρ : R) : Prop :=
  (∀ X : Fin m→Fin d→R,(∀ i,dot (X i) (X i)=1)→
    ∃ i j,i≠j ∧ ρ≤dot (X i) (X j)) ∧
  ∃ X : Fin m→Fin d→R,(∀ i,dot (X i) (X i)=1) ∧
    ∀ i j,i≠j→dot (X i) (X j)≤ρ

theorem paper_orthoplex_packing_zero (k g : Nat) (hk : 1<k) :
    @IsPackingCorrelation ((k+k)+g) (k+g) 0 :=
  orthoplex_packing_is_zero k g hk

theorem paper_orthoplex_packing_unique (k g : Nat) (hk : 1<k) (ρ : R)
    (hρ : @IsPackingCorrelation ((k+k)+g) (k+g) ρ) : ρ=0 := by
  obtain ⟨H,⟨X,hX,hUp⟩⟩ := paper_orthoplex_packing_zero k g hk
  obtain ⟨U,⟨Y,hY,hDn⟩⟩ := hρ
  obtain ⟨i,j,ne,h0⟩ := H Y hY
  obtain ⟨a,b,nab,hR⟩ := U X hX
  have J := hDn i j ne
  have K := hUp a b nab
  grind

noncomputable def paperSoftEnergy {m d : Nat} (γ ρ : R) (X : Fin m→Fin d→R) : R :=
  finSum (fun i=>finSum (fun j=>if i=j then 0 else realExp (((d:R)*γ/4)*(dot (X i) (X j)-ρ))))

theorem centered_paper_energy_is_ordered_energy {m d : Nat} (γ : R) (X : Fin m→Fin d→R) :
    paperSoftEnergy γ 0 X=orderedTangentEnergy realExp ((d:R)*γ/4) X := by
  unfold paperSoftEnergy orderedTangentEnergy
  congr
  funext i
  congr
  funext j
  split <;> grind

def LimitAtPositiveInfinity (f : R→R) (c : R) : Prop :=
  ∀ ε:R,0<ε→∃ A:R,0<A ∧ ∀ s:R,A≤s→f s-c<ε ∧ c-f s<ε

/-- The minimum characterization in the paper's Eq. (30). No probability model is assumed here. -/
def IsPaperSoftMinimum (k g : Nat) (ρ : R) (V : R→R) : Prop :=
  ∀ γ,0<γ→
    (∀ X : Fin ((k+k)+g)→Fin (k+g)→R,
      (∀ i,dot (X i) (X i)=1)→V γ≤paperSoftEnergy γ ρ X) ∧
    (∃ X : Fin ((k+k)+g)→Fin (k+g)→R,
      (∀ i,dot (X i) (X i)=1) ∧ paperSoftEnergy γ ρ X=V γ)

theorem paper_soft_optimum_limit (k g : Nat) (hk : 3≤k) (g1 : 1≤g) (g3 : g≤3)
    (ρ : R) (hρ : @IsPackingCorrelation ((k+k)+g) (k+g) ρ)
    (V : R→R) (hV : IsPaperSoftMinimum k g ρ V) :
    LimitAtPositiveInfinity V (4*((k:R)*(k:R)-(k:R))) := by
  have rho := paper_orthoplex_packing_unique k g (by omega) ρ hρ
  subst ρ
  intro ε hε
  obtain ⟨A,hA,H⟩ := square_free_variational_energy_optimum k g hk g1 g3 (ε/2) (by grind)
  let n : R := ((k+g:Nat):R)
  let T : R := 4*A/n
  have n0 : 0<n := by
    have J : (1:R)≤((k+g:Nat):R) := nat_real_le (m:=1) (n:=k+g) (by omega)
    dsimp [n];grind
  have T0 : 0<T := by
    have J := AwgnFieldToolkit.mul_pos (show 0<4*A by grind) (inverse_positive_of_positive n n0)
    dsimp [T]
    grind
  have Tn : T*n=4*A := AwgnFieldToolkit.div_mul_cancel (by grind)
  refine ⟨T,T0,fun s hs=>?_⟩
  have W := AwgnFieldToolkit.mul_le_mul_of_nonneg_right hs (AwgnFieldToolkit.le_of_lt n0)
  rw [Tn] at W
  have scale : A≤n*s/4 := by grind
  obtain ⟨hLo,⟨Y,hY,TY⟩⟩ := H (n*s/4) scale
  obtain ⟨lower,⟨X,hX,TX⟩⟩ := hV s (by grind)
  have P := lower Y hY
  have Q := hLo X hX
  rw [centered_paper_energy_is_ordered_energy] at P TX
  change V s≤orderedTangentEnergy realExp (n*s/4) Y at P
  change orderedTangentEnergy realExp (n*s/4) X=V s at TX
  rw [TX] at Q
  grind

theorem limit_at_infinity_transfer (f g : R→R) (c : R)
    (h : LimitAtPositiveInfinity f c) (hg : LimitAtPositiveInfinity (fun t=>g t-f t) 0) :
    LimitAtPositiveInfinity g c := by
  intro ε hε
  obtain ⟨A,hA,H⟩ := h (ε/2) (by grind)
  obtain ⟨B,hB,J⟩ := hg (ε/2) (by grind)
  refine ⟨A+B,by grind,fun t ht=>?_⟩
  have P := H t (by grind)
  have Q := J t (by grind)
  dsimp only at Q
  grind

/-- Conditional on the normalized-error comparison of the paper's Eq. (34). -/
theorem paper_normalized_error_limit_of_transfer (k g : Nat) (hk : 3≤k) (g1 : 1≤g) (g3 : g≤3)
    (ρ : R) (hρ : @IsPackingCorrelation ((k+k)+g) (k+g) ρ)
    (V normalizedML : R→R) (hV : IsPaperSoftMinimum k g ρ V)
    (publishedTransfer : LimitAtPositiveInfinity (fun γ=>normalizedML γ-V γ) 0) :
    LimitAtPositiveInfinity normalizedML (4*((k:R)*(k:R)-(k:R))) :=
  limit_at_infinity_transfer V normalizedML _ (paper_soft_optimum_limit k g hk g1 g3 ρ hρ V hV) publishedTransfer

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
