import AWGNPhysicalMaskedOwnProxy
import AWGNActualMixedPairSingleton
import AWGNDualFiniteReceiverBounds

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

noncomputable def virtualOwnerTag {a m : Nat} (labels : Fin a→CentroidBlock m)
    (D : CentroidBlock m) : Option (Fin a) := by
  classical
  exact if H : ∃ i,D=labels i then some (Classical.choose H) else none

theorem virtual_owner_some_label {a m : Nat} (labels : Fin a→CentroidBlock m)
    (D : CentroidBlock m) (i : Fin a) (h : virtualOwnerTag labels D=some i) : D=labels i := by
  classical
  unfold virtualOwnerTag at h
  split at h
  · rename_i A
    cases Option.some.inj h
    exact Classical.choose_spec A
  · contradiction

theorem virtual_owner_none_outside {a m : Nat} (labels : Fin a→CentroidBlock m)
    (D : CentroidBlock m) (h : virtualOwnerTag labels D=none) : ∀ i,D≠labels i := by
  classical
  unfold virtualOwnerTag at h
  split at h
  · contradiction
  · rename_i A
    exact fun i hi=>A ⟨i,hi⟩

set_option maxHeartbeats 4700000 in
theorem physical_labelled_virtual_proxy {m n a b d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R)
    (K H Q S G : R) (K0 : 0≤K) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (lab : Fin a→CentroidBlock m) (labG : ∀ i,good (lab i)) (inj : Function.Injective lab)
    (g : Fin a→Fin b) (live : Fin a→Bool)
    (α θ : Nat→Fin a→R) (w lam L P : Nat→Fin b→R) (D : Nat→Fin b→Fin b→R)
    (A : Nat→Fin d→R) (B : Nat→Fin d→R)
    (ext : ∀ i,live i=true→RelativeScoreTail (fun t=>dot (Z t (lab i)) (A t)) (fun t=>dot (Z t (lab i)) (B t)) K)
    (axisC : ∃ C:R,0≤C ∧ ∀ t i j,o i=lab j→live j=true→
      realAbs (dot (W t i) (B t))≤C*s t*(K-dot (Z t (lab j)) (A t)))
    (zero : ∀ t i j,o i=lab j→live j=false→dot (W t i) (B t)=0)
    (free : ∀ i,(∀ j,o i≠lab j)→∃ f : Fin d→R,∀ j,RealConverges (fun t=>Z t (o i) j) (f j))
    (freeB : ∀ i,(∀ j,o i≠lab j)→RealConverges (fun t=>realAbs (dot (W t i) (B t))) 0)
    (mass : ∀ t,finSum (fun i=>if live i then θ t i else 0)=1) :
    let hw := fr.2.2.2.2.2.2.2.1
    let X := fun t i=>Z t (lab i)
    let Nx := fun t i=>centroidRawProfile (X t i)
    VirtualOwnerScaleFamily g s α θ Nx w lam L P D →
    (∀ t i j,g i≠g j→(α t i*α t j)*(K-dot (X t i) (X t j))≤D t (g i) (g j)) →
    (∀ t,orthogonalResidual (W t) (hw t) (B t)=orthogonalResidual (W t) (hw t) (A t)) →
    let V := fun t=>coordinates (maskOwnerSource live (X t)) (θ t)
    ∃ J : Nat,RelativeScoreTail (fun t=>dot (V (t+J)) (A (t+J)))
      (fun t=>dot (orthogonalResidual (W (t+J)) (hw (t+J)) (V (t+J)))
        (orthogonalResidual (W (t+J)) (hw (t+J)) (A (t+J)))) K := by
  classical
  intro hw X Nx vs dom abs V
  let tag := fun i=>virtualOwnerTag lab (o i)
  have tag_eq i j (ij : tag i=some j) : o i=lab j := virtual_owner_some_label _ _ _ ij
  have no_tag i (ij : tag i=none) : ∀ j,o i≠lab j := virtual_owner_none_outside _ _ ij
  let Nw := fun t i=>centroidRawProfile (Z t (o i))
  let Pf := fun t i=>if tag i=none then Nw t i else (0:R)
  let Bf := fun t i=>if tag i=none then realAbs (dot (W t i) (B t)) else (0:R)
  have Pl i : ∃ x,RealConverges (fun t=>Pf t i) x := by
    by_cases E : tag i=none
    · obtain ⟨f,hf⟩ := free i (no_tag i E)
      refine ⟨centroidRawProfile f,?_⟩
      simpa only [Pf,E,ite_true,Nw,centroidRawProfile] using
        limit_add _ _ _ _ (limit_const 1) (coord_size_general_limit _ _ hf)
    · exact ⟨0,by simpa only [Pf,E,ite_false] using limit_const (0:R)⟩
  obtain ⟨F,Fp,FF⟩ := finite_convergent_family_has_uniform_absolute_bound Pf (fun i=>Classical.choose (Pl i))
    (fun i=>Classical.choose_spec (Pl i))
  have fl i : RealConverges (fun t=>Bf t i) 0 := by
    by_cases E : tag i=none
    · simpa only [Bf,E,ite_true] using freeB i (no_tag i E)
    · simpa only [Bf,E,ite_false] using limit_const (0:R)
  obtain ⟨Jb,Jbp,Jbb⟩ := finite_convergent_family_has_uniform_absolute_bound Bf (fun _=>0) fl
  obtain ⟨C,C0,CCE⟩ := axisC
  let C' := C+S
  have H0 := fr.2.2.1
  have Q0 := fr.2.2.2.1
  have S0 := fr.2.2.2.2.1
  have G0 := fr.2.2.2.2.2.1
  have C'0 : 0≤C' := by dsimp [C'];grind only
  have gc := fr.2.2.2.2.2.2.2.2.2.2.2.1
  have fc := fr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have gs := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have fs := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine physical_masked_virtual_receiver_own_proxy W hw X B tag g live s α θ Nx w lam L P D vs Nw
    H Q G F K C' Jb H0 Q0 G0 (le_of_lt Fp) K0 C'0 (le_of_lt Jbp)
    (fun t i=>centroid_raw_profile_nonneg _) (fun t i j eq=>by dsimp [Nw,Nx,X];rw [tag_eq i j eq])
    (fun t i eq=>by
      have H := FF t i
      simp only [Pf,eq,ite_true] at H
      have Q := realAbs_bounds (Nw t i)
      grind only)
    gc ?_ ?_ ?_ mass A ext ?_ (fun t i j eq h=>zero t i j (tag_eq i j eq) h) ?_ abs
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
    have E := mul_le_mul_of_nonneg_right (show S≤C' by dsimp [C'];grind only)
      (mul_nonneg ss (vs.g0 t u i neq))
    dsimp only [X] at U
    change realAbs (dot (W t j) (Z t (lab i)))*(α t u*α t i)≤C'*s t*D t (g u) (g i)
    calc
      _ ≤ (S*s t*(K-dot (Z t (lab u)) (Z t (lab i))))*(α t u*α t i) := T
      _ = (S*s t)*((α t u*α t i)*(K-dot (Z t (lab u)) (Z t (lab i)))) := by grind only
      _ ≤ (S*s t)*D t (g u) (g i) := U
      _ ≤ _ := by grind only
  · intro t i j eq hn
    have H := CCE t i j (tag_eq i j eq) hn
    have Cap := (ext j hn).1 t
    have T := mul_le_mul_of_nonneg_right (show C≤C' by dsimp [C'];grind only)
      (mul_nonneg (le_of_lt (vs.sp t)) (show 0≤K-dot (Z t (lab j)) (A t) by grind only))
    exact le_trans H (by dsimp only [X];grind only)
  · intro t i eq
    have H := Jbb t i
    simp only [Bf,eq,ite_true] at H
    have Q := realAbs_bounds (realAbs (dot (W t i) (B t)))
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
