import AWGNPhysicalLabelledVirtualProxy
import AWGNPhysicalMaskedVirtualCoefficientTail

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

set_option maxHeartbeats 4700000 in
theorem physical_labelled_virtual_coefficient_tail {m n a b d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R)
    (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (lab : Fin a→CentroidBlock m) (labG : ∀ i,good (lab i)) (inj : Function.Injective lab)
    (g : Fin a→Fin b) (live : Fin a→Bool)
    (α θ : Nat→Fin a→R) (w lam L P : Nat→Fin b→R) (D : Nat→Fin b→Fin b→R)
    (free : ∀ i,(∀ j,o i≠lab j)→∃ f : Fin d→R,∀ j,RealConverges (fun t=>Z t (o i) j) (f j)) :
    let hw := fr.2.2.2.2.2.2.2.1
    let X := fun t i=>Z t (lab i)
    let Nx := fun t i=>centroidRawProfile (X t i)
    VirtualOwnerScaleFamily g s α θ Nx w lam L P D →
    (∀ t i j,g i≠g j→(α t i*α t j)*(K-dot (X t i) (X t j))≤D t (g i) (g j)) →
    let V := fun t=>coordinates (maskOwnerSource live (X t)) (θ t)
    let ρ := fun t i=>match virtualOwnerTag lab (o i) with | some j=>θ t j/s t | none=>1
    ∃ J : Nat,∃ e : Nat→R,(∀ t,0≤e t) ∧ RealConverges e 0 ∧
      ∀ t i,realAbs (projectionCoefficients (W (t+J)) (hw (t+J)) (V (t+J)) i)≤e t*ρ (t+J) i := by
  classical
  intro hw X Nx vs dom V ρ
  let tag := fun i=>virtualOwnerTag lab (o i)
  have tag_eq i j (ij : tag i=some j) : o i=lab j := virtual_owner_some_label _ _ _ ij
  have no_tag i (ij : tag i=none) : ∀ j,o i≠lab j := virtual_owner_none_outside _ _ ij
  let Nw := fun t i=>centroidRawProfile (Z t (o i))
  let Pf := fun t i=>if tag i=none then Nw t i else (0:R)
  have Pl i : ∃ x,RealConverges (fun t=>Pf t i) x := by
    by_cases E : tag i=none
    · obtain ⟨f,hf⟩ := free i (no_tag i E)
      refine ⟨centroidRawProfile f,?_⟩
      simpa only [Pf,E,ite_true,Nw,centroidRawProfile] using
        limit_add _ _ _ _ (limit_const 1) (coord_size_general_limit _ _ hf)
    · exact ⟨0,by simpa only [Pf,E,ite_false] using limit_const (0:R)⟩
  obtain ⟨F,Fp,FF⟩ := finite_convergent_family_has_uniform_absolute_bound Pf (fun i=>Classical.choose (Pl i))
    (fun i=>Classical.choose_spec (Pl i))
  have H0 := fr.2.2.1
  have Q0 := fr.2.2.2.1
  have S0 := fr.2.2.2.2.1
  have G0 := fr.2.2.2.2.2.1
  have gc := fr.2.2.2.2.2.2.2.2.2.2.2.1
  have fc := fr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have gs := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have fs := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine physical_masked_virtual_coefficient_tail W hw X tag g live s α θ Nx w lam L P D vs Nw
    H Q G F S H0 Q0 G0 (le_of_lt Fp) S0
    (fun t i=>centroid_raw_profile_nonneg _) (fun t i j eq=>by dsimp [Nw,Nx,X];rw [tag_eq i j eq])
    (fun t i eq=>by
      have H := FF t i
      simp only [Pf,eq,ite_true] at H
      have Q := realAbs_bounds (Nw t i)
      grind only)
    gc ?_ ?_ ?_
  · intro t i j u v hi hj neq
    have ne : o i≠o j := fun e=>neq (congrArg g (inj ((tag_eq i u hi).symm.trans (e.trans (tag_eq j v hj)))))
    have h := gs t i j ne
    rw [tag_eq i u hi,tag_eq j v hj] at h
    have P := mul_nonneg (le_of_lt (vs.ap t u)) (le_of_lt (vs.ap t v))
    have T := mul_le_mul_of_nonneg_right h P
    have ss := le_of_lt (vs.sp t)
    have u := mul_le_mul_of_nonneg_left (dom t u v neq) (mul_nonneg G0 (mul_nonneg ss ss))
    dsimp only [X] at u
    exact le_trans T (by grind only)
  · intro t i j
    have H := fc t (lab i) (labG i) j
    rw [dot_comm] at H
    change realAbs (dot (W t j) (Z t (lab i)))≤Q*s t*centroidRawProfile (Z t (o j))*centroidRawProfile (Z t (lab i))
    exact le_trans H (by grind only)
  · intro t i j u hj neq
    have ne : o j≠lab i := fun e=>neq (congrArg g (inj ((tag_eq j u hj).symm.trans e)))
    have h := fs t j (lab i) (labG i) ne
    rw [tag_eq j u hj] at h
    have P := mul_nonneg (le_of_lt (vs.ap t u)) (le_of_lt (vs.ap t i))
    have T := mul_le_mul_of_nonneg_right h P
    have ss := le_of_lt (vs.sp t)
    have U := mul_le_mul_of_nonneg_left (dom t u i neq) (mul_nonneg S0 ss)
    dsimp only [X] at U
    change realAbs (dot (W t j) (Z t (lab i)))*(α t u*α t i)≤S*s t*D t (g u) (g i)
    calc
      _ ≤ (S*s t*(K-dot (Z t (lab u)) (Z t (lab i))))*(α t u*α t i) := T
      _ = (S*s t)*((α t u*α t i)*(K-dot (Z t (lab u)) (Z t (lab i)))) := by grind only
      _ ≤ _ := U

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
