import AWGNMultistageRegularFullActivation
import AWGNPairRegularSupportOwnerMaps

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 6100000 in
theorem pair_regular_masked_prior_active_entries {r b d : Nat}
    (S : Fin r→Fin b) (Si : Function.Injective S)
    (s N : Nat→R) (u : Nat→Fin (2+b)→R) (P : Nat→Fin (2+b)→R)
    (X : Nat→Fin (2+b)→Fin d→R) (K : R) (Np : ∀ t,0<N t)
    (co : ∀ i j,NestedPairCoarseGauges s (fun t=>u t (pairRegularA i)) (fun t=>u t (pairRegularA j))
      (fun t=>P t (pairRegularA i)) (fun t=>P t (pairRegularA j)))
    (sh : ∀ i j,pairRegularGroup i≠pairRegularGroup j→NestedDirectedSharpGauges s (fun t=>u t i) (fun t=>u t j)
      (fun t=>K-dot (X t i) (X t j))) :
    let d := fun t i=>u t (pairSupportIn S i)/N t
    ∀ i j,i≠j→
      (NestedPairCoarseGauges s (fun t=>d t i) (fun t=>d t j)
        (fun t=>P t (pairSupportIn S i)) (fun t=>P t (pairSupportIn S j))) ∨
      (NestedDirectedSharpGauges s (fun t=>d t i) (fun t=>d t j)
        (fun t=>K-dot (X t (pairSupportIn S i)) (X t (pairSupportIn S j)))) := by
  intro d i j ne
  let x := pairSupportIn S i
  let y := pairSupportIn S j
  have E t i' : (1/N t)*u t (pairSupportIn S i')=d t i' := by dsimp [d];grind only
  by_cases sep : pairRegularGroup x≠pairRegularGroup y
  · exact Or.inr (nested_directed_sharp_common_rescale s _ _ _ _ _ (fun t=>1/N t) 1 1
      (fun t=>inverse_positive_of_positive _ (Np t)) (by grind only) (by grind only)
      (fun t=>by rw [Lean.Grind.Semiring.one_mul,E];exact AwgnFieldToolkit.le_refl)
      (fun t=>by rw [Lean.Grind.Semiring.one_mul,E];exact AwgnFieldToolkit.le_refl) (sh _ _ sep))
  · left
    have xne : x≠y := fun e=>ne ((pair_support_in_injective S Si) e)
    have eq : pairRegularGroup x=pairRegularGroup y := Classical.byContradiction sep
    have model (x y : Fin (2+b)) (ne : x≠y) (eq : pairRegularGroup x=pairRegularGroup y) :
        NestedPairCoarseGauges s (fun t=>u t x) (fun t=>u t y) (fun t=>P t x) (fun t=>P t y) := by
      revert ne eq
      let C := fun x y=>x≠y→pairRegularGroup x=pairRegularGroup y→
        NestedPairCoarseGauges s (fun t=>u t x) (fun t=>u t y) (fun t=>P t x) (fun t=>P t y)
      change C x y
      revert y
      refine Fin.addCases (motive:=fun x=>∀ y,C x y) ?_ ?_ x
      · intro i y
        refine Fin.addCases (motive:=fun y=>C (pairRegularA i) y) ?_ ?_ y
        · exact fun j _ _=>co i j
        · intro j _ eq
          change pairRegularGroup (pairRegularA i)=pairRegularGroup (pairRegularB j) at eq
          have Q : (0:Fin (b+1))=j.succ := by simpa only [pairRegularGroup,pairRegular_A,pairRegular_B] using eq
          exact False.elim (Fin.succ_ne_zero j Q.symm)
      · intro i y
        refine Fin.addCases (motive:=fun y=>C (pairRegularB i) y) ?_ ?_ y
        · intro j _ eq
          change pairRegularGroup (pairRegularB i)=pairRegularGroup (pairRegularA j) at eq
          have Q : i.succ=(0:Fin (b+1)) := by simpa only [pairRegularGroup,pairRegular_A,pairRegular_B] using eq
          exact False.elim (Fin.succ_ne_zero i Q)
        · intro j ne eq
          change pairRegularGroup (pairRegularB i)=pairRegularGroup (pairRegularB j) at eq
          have Q : i.succ=j.succ := by simpa only [pairRegularGroup,pairRegular_B] using eq
          exact False.elim (ne (congrArg pairRegularB (Fin.succ_inj.mp Q)))
    apply nested_pair_coarse_common_rescale s _ _ _ _ _ _ (fun t=>1/N t)
      (fun t=>inverse_positive_of_positive _ (Np t)) ?_ ?_ (model _ _ xne eq)
    · intro t
      rw [E]
      have Q := AwgnFieldToolkit.mul_le_mul_of_nonneg_left
        (show (1:R)≤2 by grind only) (le_of_lt (inverse_positive_of_positive _ (Np t)))
      -- All actual inputs are positive; derive it from the coarse gauge's positive lower comparison.
      obtain ⟨⟨la,ai,aj,LL,PP,lp,ap,jp,L0,lo,hi,pI,pJ,sm⟩⟩ := model _ _ xne eq
      have p := AwgnFieldToolkit.mul_pos (lp t) (ap t)
      have pp := AwgnFieldToolkit.mul_pos (inverse_positive_of_positive _ (Np t)) (show 0<u t x by have H:=lo t;grind only)
      dsimp only [d]
      change u t x/N t≤2*(u t x/N t)
      grind only
    · intro t
      rw [E]
      have p : 0<u t y := by
        obtain ⟨⟨la,ai,aj,LL,PP,lp,ap,jp,L0,lo,hi,pI,pJ,sm⟩⟩ := model y x xne.symm eq.symm
        have p := AwgnFieldToolkit.mul_pos (lp t) (ap t)
        have h := lo t
        grind only
      have H := AwgnFieldToolkit.mul_pos (inverse_positive_of_positive _ (Np t)) p
      dsimp only [d]
      change u t y/N t≤2*(u t y/N t)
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
