import AWGNEighthPairSingletonCoupledInstantiation
import AWGNFiniteReceiverAfterScaledInactiveSolve

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg le_trans)

set_option maxHeartbeats 4600000 in
theorem eighth_pair_singleton_finite_normalized_cross_after_solve {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R)
    (K H Q S G : R) (K0 : 0≤K) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A B : Fin 2→CentroidBlock m) (D F : CentroidBlock m)
    (Θ : Nat→Fin 2→R) (μ eps κ : Nat→R) (rawWeight : Nat→Fin 5→R) (L : R)
    (sp : ∀ t,0<s t) (ep0 : ∀ t,0≤eps t) (epL : RealConverges eps 0)
    (κ0 : ∀ t,0≤κ t) (κL : RealConverges κ L)
    (tp : ∀ t i,0≤Θ t i) (mp : ∀ t,0≤μ t) (mass : ∀ t,finSum (Θ t)+μ t=1) :
    let hw := fr.2.2.2.2.2.2.2.1
    let tail : Fin 3→CentroidBlock m := Fin.cases D B
    let lab := pairSingletonJoin A tail
    let U := fun t j=>coordinates (fun i=>Z t (A i)) (Θ t) j+μ t*Z t D j
    let X := fun t=>projectionCoefficients (W t) (hw t) (U t)
    let P := fun t=>orthogonalResidual (W t) (hw t) (U t)
    let Rf := fun t=>orthogonalResidual (W t) (hw t) (Z t F)
    (∀ i,good (lab i)) → good F → (∀ i,F≠lab i) →
    (∃ f : Fin d→R,∀ j,RealConverges (fun t=>Z t F j) (f j)) →
    (∀ t i,pairSingletonActive i=true→rawWeight t i=pairSingletonRawWeights Θ μ t i) →
    (∀ t r,realAbs (X t r)≤eps t*(match virtualOwnerTag lab (o r) with | some i=>rawWeight t i/s t | none=>1)) →
    (∀ r,(virtualOwnerTag B (o r)).isSome=true→RealConverges (fun t=>realAbs (κ t*X t r)) 0) →
    ∃ e h : Nat→R,(∀ t,0≤e t) ∧ (∀ t,0≤h t) ∧ RealConverges e 0 ∧ RealConverges h 0 ∧
      ∀ t,realAbs (κ t*(dot (U t) (Z t F)-dot (P t) (Rf t)))≤e t*(κ t*(K-dot (U t) (Z t F)))+h t := by
  intro hw tail lab U X P Rf gl fg fd fl weight coef deadL
  let oa := fun r=>pairSingletonActiveOwner lab (o r)
  let ob := fun r=>virtualOwnerTag B (o r)
  let dead := fun r=>(ob r).isSome
  let ZA := pairSingletonRawAtoms lab Z
  let θ := pairSingletonRawWeights Θ μ
  have opl i : ∀ r,oa r=some i→o r=lab i ∧ pairSingletonActive i=true ∧ virtualOwnerTag lab (o r)=some i :=
    fun r=> (pair_singleton_active_owner_info A B D (o r)).1 i
  have outside r (jb : ob r=none) (ja : oa r=none) : ∀ i,o r≠lab i :=
    (pair_singleton_active_owner_info A B D (o r)).2.2 ja jb
  have θEq t : coordinates (ZA t) (θ t)=U t := by
    have F : (fun i=>Z t (lab i))=pairSingletonJoin (fun i=>Z t (A i)) (fun i=>Z t (tail i)) := by
      funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun _=>rfl) j) i
    dsimp only [ZA,pairSingletonRawAtoms,θ,pairSingletonRawWeights]
    rw [F]
    exact (pair_singleton_masked_physical_weight _ _ _ _).1
  have tm t : finSum (θ t)=1 := (pair_singleton_head_mass _ _).trans (mass t)
  have t0 t i : 0≤θ t i := by
    cases H:pairSingletonActive i
    · simp only [θ,pairSingletonRawWeights,H,Bool.false_eq_true,ite_false]
      exact AwgnFieldToolkit.le_refl
    · have G : 0≤pairSingletonJoin (Θ t) (fun _ : Fin 3=>μ t) i :=
        Fin.cases (tp t 0) (fun j=>Fin.cases (tp t 1) (fun _=>mp t) j) i
      simpa only [θ,pairSingletonRawWeights,H,ite_true] using G
  have zeroB r (I : dead r=false) : ob r=none := by
    cases H:ob r
    · rfl
    · simp only [dead,H,Option.isSome_some,Bool.true_eq_false] at I
  have activeCoef t r j (_ : dead r=false) (O : oa r=some j) :
      realAbs (projectionCoefficients (W t) (hw t) (coordinates (ZA t) (θ t)) r)≤eps t*(θ t j/s t) := by
    obtain ⟨_,a,tag⟩ := opl j r O
    rw [θEq]
    have H := coef t r
    simpa only [tag,weight t j a,θ] using H
  have freeCoef t r (I : dead r=false) (O : oa r=none) :
      realAbs (projectionCoefficients (W t) (hw t) (coordinates (ZA t) (θ t)) r)≤eps t := by
    rw [θEq]
    have h := virtual_owner_tag_eq_none _ _ (outside r (zeroB r I) O)
    simpa only [h,Lean.Grind.Semiring.mul_one] using coef t r
  obtain ⟨W0,WL⟩ := fr.2.2.2.2.2.2.2.2.1
  obtain ⟨f,fL⟩ := fl
  obtain ⟨C,Cp,Bnd⟩ := moving_owner_finite_receiver_uniform_dot W W0 (fun t=>Z t F) f WL fL
  have cap := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have axis := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have S0 := fr.2.2.2.2.1
  have capZ t i : dot (ZA t i) (Z t F)≤K := by
    cases I:pairSingletonActive i
    · have F : ZA t i=(fun _ : Fin d=>(0:R)) := by simp only [ZA,pairSingletonRawAtoms,maskOwnerSource,I,Bool.false_eq_true,ite_false]
      rw [F,dot_comm (fun _ : Fin d=>(0:R)),AwgnFieldProjection.dot_zero_right]
      exact K0
    · simpa only [ZA,pairSingletonRawAtoms,maskOwnerSource,I,ite_true] using cap t _ _ (gl i) fg (Ne.symm (fd i))
  have sharpF t r j (_ : dead r=false) (O : oa r=some j) :
      realAbs (dot (W t r) (Z t F))≤S*s t*(K-dot (ZA t j) (Z t F)) := by
    obtain ⟨E,act,_⟩ := opl j r O
    have H := axis t r F fg (by rw [E];exact Ne.symm (fd j))
    rw [E] at H
    simpa only [ZA,pairSingletonRawAtoms,maskOwnerSource,act,ite_true] using H
  have Fscore := finite_receiver_after_scaled_inactive_unit_solve W hw ZA (fun t=>Z t F) oa dead θ s eps κ K S C L
    sp ep0 epL S0 (le_of_lt Cp) κ0 κL t0 tm capZ sharpF
    (fun t i=>by rw [dot_comm (W t i)];exact Bnd t i)
    activeCoef freeCoef (fun r b=>by simpa only [θEq] using deadL r b)
  simpa only [θEq] using Fscore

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
