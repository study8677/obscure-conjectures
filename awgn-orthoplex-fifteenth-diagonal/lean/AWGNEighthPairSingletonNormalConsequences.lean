import AWGNEighthPairSingletonFiniteInstantiation
import AWGNCoupledPhysicalDeficitLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

theorem convergence_from_common_tail (x : Nat→R) (a : R) (J : Nat)
    (H : RealConverges (fun t=>x (t+J)) a) : RealConverges x a := by
  intro ε ep
  obtain ⟨N,Nh⟩ := H ε ep
  refine ⟨N+J,fun t ht=>?_⟩
  have E := Nh (t-J) (by omega)
  simpa only [Nat.sub_add_cancel (show J≤t by omega)] using E

set_option maxHeartbeats 5400000 in
theorem eighth_pair_singleton_normalized_atoms_and_finite_cross {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R)
    (K H Q S G : R) (K0 : 0≤K) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (Θ : Nat→Fin 2→R) (μ eps κ : Nat→R) (rawWeight : Nat→Fin 5→R) (L : R)
    (q : Fin d→R) (v : Fin 2→Fin d→R)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0) (ep0 : ∀ t,0≤eps t) (epL : RealConverges eps 0)
    (κ0 : ∀ t,0≤κ t) (κL : RealConverges κ L)
    (tp : ∀ t i,0≤Θ t i) (mp : ∀ t,0≤μ t) (mass : ∀ t,finSum (Θ t)+μ t=1) :
    let hw := fr.2.2.2.2.2.2.2.1
    let tail : Fin 3→CentroidBlock m := Fin.cases D B
    let lab := pairSingletonJoin A tail
    let U := fun t j=>coordinates (fun i=>Z t (A i)) (Θ t) j+μ t*Z t D j
    let X := fun t=>projectionCoefficients (W t) (hw t) (U t)
    let z := fun t i=>compactSiteWeight (fun _ : Fin 1=> Z t (B i)) 0
    let p := fun t=>orthogonalResidual (W t) (hw t) (U t)
    let bProj := fun t i=>orthogonalResidual (W t) (hw t) (Z t (B i))
    (∀ i,good (lab i)) → Function.Injective lab →
    (∀ E,good E→(∀ i,E≠lab i)→∃ y : Fin d→R,∀ j,RealConverges (fun t=>Z t E j) (y j)) →
    (∀ t i,pairSingletonActive i=true→rawWeight t i=pairSingletonRawWeights Θ μ t i) →
    (∀ t r,realAbs (X t r)≤eps t*(match virtualOwnerTag lab (o r) with | some i=>rawWeight t i/s t | none=>1)) →
    (∀ i,RealConverges (fun t=>z t i) 0) →
    (∀ i j,RealConverges (fun t=>z t i*bProj t i j) (v i j)) →
    (∀ j,RealConverges (fun t=>κ t*p t j) (q j)) →
    (∀ i,dot q (v i)≤0) ∧
    (∀ i,RealConverges (fun t=>κ t*(s t*(K-dot (U t) (Z t (B i))))) 0) ∧
    (∀ F,good F→(∀ i,F≠lab i)→
      ∃ e h : Nat→R,(∀ t,0≤e t) ∧ (∀ t,0≤h t) ∧ RealConverges e 0 ∧ RealConverges h 0 ∧
      ∀ t,realAbs (κ t*(dot (U t) (Z t F)-dot (p t) (orthogonalResidual (W t) (hw t) (Z t F))))≤
        e t*(κ t*(K-dot (U t) (Z t F)))+h t) := by
  intro hw tail lab U X z p bProj gl inj finite wg coef zL vL qL
  have ⟨⟨J,e,a,e0,a0,eL,aL,err⟩,dead⟩ :=
    eighth_pair_singleton_coupled_atoms_and_scaled_dead W Z o good s K H Q S G K0 fr A B D Θ μ eps rawWeight
      sp sL ep0 epL tp mp mass gl inj finite wg coef
  have Kcap := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have bg i : good (B i) := by rw [←pair_singleton_B_slot A B D i];exact gl _
  have cap t i : dot (U t) (Z t (B i))≤K := by
    let V := pairSingletonRawAtoms lab Z
    let w := pairSingletonRawWeights Θ μ
    have w0 j : 0≤w t j := by
      cases E:pairSingletonActive j
      · simp only [w,pairSingletonRawWeights,E,Bool.false_eq_true,ite_false]
        exact AwgnFieldToolkit.le_refl
      · have H : 0≤pairSingletonJoin (Θ t) (fun _ : Fin 3=>μ t) j :=
          Fin.cases (tp t 0) (fun j=>Fin.cases (tp t 1) (fun _=>mp t) j) j
        simpa only [w,pairSingletonRawWeights,E,ite_true] using H
    have c j : dot (V t j) (Z t (B i))≤K := by
      cases E:pairSingletonActive j
      · have C : V t j=(fun _ : Fin d=>(0:R)) := by simp only [V,pairSingletonRawAtoms,maskOwnerSource,E,Bool.false_eq_true,ite_false]
        rw [C,dot_comm (fun _ : Fin d=>(0:R)),AwgnFieldProjection.dot_zero_right]
        exact K0
      · have ne : lab j≠B i := fun H=>by
          have F := inj (H.trans (pair_singleton_B_slot A B D i).symm)
          have D := congrArg pairSingletonActive F
          change pairSingletonActive j=false at D
          rw [E] at D
          contradiction
        simpa only [V,pairSingletonRawAtoms,maskOwnerSource,E,ite_true] using Kcap t _ _ (gl j) (bg i) ne
    have wm : finSum (w t)=1 := (pair_singleton_head_mass _ _).trans (mass t)
    have E : coordinates (V t) (w t)=U t := by
      have F : (fun i=>Z t (lab i))=pairSingletonJoin (fun i=>Z t (A i)) (fun i=>Z t (tail i)) := by
        funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun _=>rfl) j) i
      dsimp only [V,w,pairSingletonRawAtoms,pairSingletonRawWeights]
      rw [F]
      exact (pair_singleton_masked_physical_weight _ _ _ _).1
    rw [←E]
    exact centroid_dot_cap _ _ _ _ wm w0 c
  have shift (X : Nat→R) (x : R) (H : RealConverges X x) := convergence_after_common_tail X x H J
  have ⟨lim,pol⟩ := coupled_physical_deficit_limits (fun t=>U (t+J)) (fun t=>p (t+J))
    (fun t i=>Z (t+J) (B i)) (fun t=>bProj (t+J)) (fun t=>κ (t+J)) (fun t=>z (t+J)) K L q v
    (fun t=>κ0 _) (fun t i=>le_of_lt (compact_weight_positive _ _)) (shift _ _ κL) (fun i=>shift _ _ (zL i))
    (fun j=>shift _ _ (qL j)) (fun i j=>shift _ _ (vL i j)) (fun t=>cap (t+J)) e a e0 a0 eL aL err
  have gaps i : RealConverges (fun t=>κ t*(s t*(K-dot (U t) (Z t (B i))))) 0 := by
    have S : RealConverges (fun t=>s t/z t i) 0 := by
      have H := fr.1 _ (bg i)
      have E : (fun t=>s t/z t i)=(fun t=>s t*centroidRawProfile (Z t (B i))) := by
        funext t
        have M : z t i*centroidRawProfile (Z t (B i))=1 := compact_weight_profile_mass _ _
        have Q := AwgnFieldToolkit.div_mul_cancel (a:=s t)
          (show z t i≠0 by have H : 0<z t i := compact_weight_positive _ _;grind only)
        grind only
      rwa [E]
    let r := fun t=>κ t*(K-dot (U t) (Z t (B i)))
    have Lr : RealConverges (fun t=>z (t+J) i*r (t+J)) (-(dot q (v i))) := by
      have E : (fun t=>z (t+J) i*r (t+J))=(fun t=>κ (t+J)*z (t+J) i*(K-dot (U (t+J)) (Z (t+J) (B i)))) := by
        funext t;dsimp only [r];grind only
      rw [E];exact lim i
    have Ulim := bounded_normalized_deficit_implies_unit_gap (fun t=>s (t+J)) (fun t=>z (t+J) i)
      (fun t=>r (t+J)) _ (fun t=>compact_weight_positive _ _) (shift _ _ S) Lr
    have E : (fun t=>s (t+J)*r (t+J))=(fun t=>κ (t+J)*(s (t+J)*(K-dot (U (t+J)) (Z (t+J) (B i))))) := by
      funext t;dsimp only [r];grind only
    rw [E] at Ulim
    exact convergence_from_common_tail _ _ J Ulim
  refine ⟨pol,gaps,fun F fg fd=>?_⟩
  exact eighth_pair_singleton_finite_normalized_cross_after_solve W Z o good s K H Q S G K0 fr A B D F
    Θ μ eps κ rawWeight L sp ep0 epL κ0 κL tp mp mass gl fg fd (finite F fg fd)
    wg coef (dead κ L κ0 κL gaps)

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
