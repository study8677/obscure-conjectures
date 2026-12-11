import AWGNEighthPairSingletonOwnerMaps
import AWGNCoupledPhysicalOwnerScores
import AWGNPhysicalScaledInactiveUnitFromGaps
import AWGNDualFiniteReceiverBounds

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans div_mul_cancel)

def pairSingletonRawAtoms {m d : Nat} (L : Fin 5→CentroidBlock m)
    (Z : Nat→CentroidBlock m→Fin d→R) : Nat→Fin 5→Fin d→R :=
  fun t=>maskOwnerSource pairSingletonActive (fun i=>Z t (L i))

def pairSingletonRawWeights (Θ : Nat→Fin 2→R) (μ : Nat→R) : Nat→Fin 5→R :=
  fun t i=>if pairSingletonActive i then pairSingletonJoin (Θ t) (fun _ : Fin 3=>μ t) i else 0

set_option maxHeartbeats 7800000 in
theorem eighth_pair_singleton_coupled_atoms_and_scaled_dead {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R)
    (K H Q S G : R) (K0 : 0≤K) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (Θ : Nat→Fin 2→R) (μ eps : Nat→R) (rawWeight : Nat→Fin 5→R)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0) (ep0 : ∀ t,0≤eps t) (epL : RealConverges eps 0)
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
    (∃ J : Nat,∃ e a : Nat→R,(∀ t,0≤e t) ∧ (∀ t,0≤a t) ∧
      RealConverges e 0 ∧ RealConverges a 0 ∧
      ∀ t i,realAbs (z (t+J) i*(dot (U (t+J)) (Z (t+J) (B i))-dot (p (t+J)) (bProj (t+J) i)))≤
        e t*finSum (fun j=>z (t+J) j*(K-dot (U (t+J)) (Z (t+J) (B j))))+a t) ∧
    (∀ (κ : Nat→R) (L : R), (∀ t,0≤κ t) → RealConverges κ L →
      (∀ i,RealConverges (fun t=>κ t*(s t*(K-dot (U t) (Z t (B i))))) 0) →
      ∀ r,(virtualOwnerTag B (o r)).isSome=true→RealConverges (fun t=>realAbs (κ t*X t r)) 0) := by
  intro hw tail lab U X z p bProj gl inj finite weight coef
  let oa := fun r=>pairSingletonActiveOwner lab (o r)
  let ob := fun r=>virtualOwnerTag B (o r)
  let Y := fun t i=>Z t (B i)
  let ZA := pairSingletonRawAtoms lab Z
  let θ := pairSingletonRawWeights Θ μ
  let b := fun t r=>compactSiteWeight (fun _ : Fin 1=> Z t (o r)) 0
  have opl i : ∀ r,oa r=some i→o r=lab i ∧ pairSingletonActive i=true ∧ virtualOwnerTag lab (o r)=some i :=
    fun r=> (pair_singleton_active_owner_info A B D (o r)).1 i
  have outside r (jb : ob r=none) (ja : oa r=none) : ∀ i,o r≠lab i :=
    (pair_singleton_active_owner_info A B D (o r)).2.2 ja jb
  have labBg i : good (B i) := by rw [←pair_singleton_B_slot A B D i];exact gl _
  have og := fr.2.2.2.2.2.2.1
  let nf := fun t r=>if ob r=none ∧ oa r=none then centroidRawProfile (Z t (o r)) else 0
  have fL r : ∃ L : R,RealConverges (fun t=>nf t r) L := by
    classical
    by_cases I : ob r=none ∧ oa r=none
    · obtain ⟨v,vL⟩ := finite _ (og r) (outside r I.1 I.2)
      have E : (fun t=>nf t r)=(fun t=>centroidRawProfile (Z t (o r))) := by funext t;simp [nf,I]
      rw [E]
      exact ⟨centroidRawProfile v,limit_add _ _ _ _ (limit_const 1) (coord_size_general_limit _ _ vL)⟩
    · exact ⟨0,by simpa only [nf,I,ite_false] using limit_const (0:R)⟩
  obtain ⟨M,Mp,Mb⟩ := finite_convergent_family_has_uniform_absolute_bound nf _
    (fun i=>Classical.choose_spec (fL i))
  obtain ⟨J,Jp,Jb⟩ := dual_global_positive_bound_of_convergence s 0 sL
  have H0 := fr.2.2.1
  have Q0 := fr.2.2.2.1
  have S0 := fr.2.2.2.2.1
  have G0 := fr.2.2.2.2.2.1
  let C := H+Q+S+G+M+Q*J*M
  have QJM := mul_nonneg (mul_nonneg Q0 (le_of_lt Jp)) (le_of_lt Mp)
  have C0 : 0≤C := by dsimp [C];grind only
  have Cg : G≤C := by dsimp [C];grind only
  have Cq : Q≤C := by dsimp [C];grind only
  have Cs : S≤C := by dsimp [C];grind only
  have Ch : H≤C := by dsimp [C];grind only
  have Cm : M≤C := by dsimp [C];grind only
  have Cf : Q*J*M≤C := by dsimp [C];grind only
  have bp t r : 0<b t r := compact_weight_positive _ _
  have zp t r : 0<z t r := compact_weight_positive _ _
  have nb t r : 1/b t r=centroidRawProfile (Z t (o r)) := by
    have H : b t r*centroidRawProfile (Z t (o r))=1 := compact_weight_profile_mass _ _
    have B := div_mul_cancel (a:=1) (show b t r≠0 by have Q:=bp t r;grind only)
    have J := congrArg (fun u:R=>u*(1/b t r)) H
    grind only
  have nz t i : 1/z t i=centroidRawProfile (Y t i) := by
    have H : z t i*centroidRawProfile (Y t i)=1 := compact_weight_profile_mass _ _
    have B := div_mul_cancel (a:=1) (show z t i≠0 by have Q:=zp t i;grind only)
    have J := congrArg (fun u:R=>u*(1/z t i)) H
    grind only
  have bL r : RealConverges (fun t=>s t/b t r) 0 := by
    have H := fr.1 _ (og r)
    have E : (fun t=>s t/b t r)=(fun t=>s t*centroidRawProfile (Z t (o r))) := by
      funext t;have N:=nb t r;grind only
    rwa [E]
  have obEq i j (h : ob i=some j) : o i=B j := virtual_owner_some_label _ _ _ h
  have bEq t i j (h : ob i=some j) : b t i=z t j := by dsimp only [b,z];rw [obEq i j h]
  have notB i j (h : pairSingletonActive i=true) : lab i≠B j := by
    intro Eq
    have J := inj (Eq.trans (pair_singleton_B_slot A B D j).symm)
    have H := congrArg pairSingletonActive J
    change pairSingletonActive i=false at H
    rw [h] at H
    contradiction
  have cap := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have capY t i j : dot (ZA t i) (Y t j)≤K := by
    cases H:pairSingletonActive i
    · have F : ZA t i=(fun _ : Fin d=>(0:R)) := by simp only [ZA,pairSingletonRawAtoms,maskOwnerSource,H,Bool.false_eq_true,ite_false]
      rw [F,dot_comm (fun _ : Fin d=>(0:R)),AwgnFieldProjection.dot_zero_right]
      exact K0
    · simpa only [ZA,pairSingletonRawAtoms,maskOwnerSource,H,ite_true,Y] using cap t _ _ (gl i) (labBg j) (notB i j H)
  have t0 t i : 0≤θ t i := by
    cases H:pairSingletonActive i
    · simp only [θ,pairSingletonRawWeights,H,Bool.false_eq_true,ite_false]
      exact AwgnFieldToolkit.le_refl
    · have G : 0≤pairSingletonJoin (Θ t) (fun _ : Fin 3=>μ t) i :=
        Fin.cases (tp t 0) (fun j=>Fin.cases (tp t 1) (fun _=>mp t) j) i
      simpa only [θ,pairSingletonRawWeights,H,ite_true] using G
  have θEq t : coordinates (ZA t) (θ t)=U t := by
    have F : (fun i=>Z t (lab i))=pairSingletonJoin (fun i=>Z t (A i)) (fun i=>Z t (tail i)) := by
      funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun _=>rfl) j) i
    dsimp only [ZA,pairSingletonRawAtoms,θ,pairSingletonRawWeights]
    rw [F]
    exact (pair_singleton_masked_physical_weight _ _ _ _).1
  have tm t : finSum (θ t)=1 := (pair_singleton_head_mass _ _).trans (mass t)
  have ownx' t i j (_ : ob i=none) (h : oa i=some j) : realAbs (X t i)≤eps t*(θ t j/s t) := by
    obtain ⟨_,ha,ht⟩ := opl j i h
    have H := coef t i
    simpa only [ht,weight t j ha,θ] using H
  have freex t i (hb : ob i=none) (ha : oa i=none) : realAbs (X t i)≤eps t := by
    have E := virtual_owner_tag_eq_none _ _ (outside i hb ha)
    have H := coef t i
    simpa only [E,Lean.Grind.Semiring.mul_one] using H
  have s0 t := le_of_lt (sp t)
  have absN t r (hb : ob r=none) (ha : oa r=none) : 1/b t r≤M := by
    have H:=Mb t r
    have E : nf t r=centroidRawProfile (Z t (o r)) := by simp only [nf,hb,ha,and_self,ite_true]
    rw [E] at H
    rw [nb]
    have J := realAbs_bounds (centroidRawProfile (Z t (o r)))
    grind only
  have freeN t r (hb : ob r=none) (ha : oa r=none) : 1/b t r≤C := le_trans (absN t r hb ha) Cm
  have rowAxis := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sharp := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have coarse := fr.2.2.2.2.2.2.2.2.2.2.2.1
  have cy := fr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have bPos t i : 0≤1/b t i := le_of_lt (inverse_positive_of_positive _ (bp t i))
  have zPos t i : 0≤1/z t i := le_of_lt (inverse_positive_of_positive _ (zp t i))
  have coarse' t i j : realAbs (axisDefect (W t) i j)≤C*(s t*s t)*(1/b t i)*(1/b t j) := by
    rw [nb,nb]
    have K := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right Ch (mul_nonneg (s0 t) (s0 t)))
      (centroid_raw_profile_nonneg (Z t (o i)))) (centroid_raw_profile_nonneg (Z t (o j)))
    exact le_trans (coarse t i j) K
  have coarseY t i j : realAbs (dot (W t i) (Y t j))≤C*s t*(1/b t i)*(1/z t j) := by
    rw [nb,nz,dot_comm (W t i)]
    have H := cy t (B j) (labBg j) i
    have Hr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Cq (s0 t))
      (centroid_raw_profile_nonneg (Z t (o i)))) (centroid_raw_profile_nonneg (Y t j))
    dsimp only [Y] at Hr ⊢
    exact le_trans H (by grind only)
  have axisB t i j k (O : ob i=some j) :
      realAbs (dot (W t i) (ZA t k))≤C*s t*(K-dot (ZA t k) (Y t j)) := by
    cases E:pairSingletonActive k
    · have F : ZA t k=(fun _ : Fin d=>(0:R)) := by simp only [ZA,pairSingletonRawAtoms,maskOwnerSource,E,Bool.false_eq_true,ite_false]
      rw [F,AwgnFieldProjection.dot_zero_right,dot_comm (fun _ : Fin d=>(0:R)),AwgnFieldProjection.dot_zero_right]
      have Z0 : realAbs (0:R)=0 := by unfold realAbs;split <;> grind only
      rw [Z0]
      exact mul_nonneg (mul_nonneg C0 (s0 t)) (show 0≤K-0 by grind only)
    · have H := rowAxis t i (lab k) (gl k) (by rw [obEq i j O];exact Ne.symm (notB k j E))
      rw [obEq i j O,dot_comm (Z t (B j))] at H
      simp only [ZA,pairSingletonRawAtoms,maskOwnerSource,E,ite_true,Y]
      have M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Cs (s0 t))
        (show 0≤K-dot (Z t (lab k)) (Z t (B j)) by have H:=cap t _ _ (gl k) (labBg j) (notB k j E);grind only)
      exact le_trans H M
  have cross t i j u v (bi : ob i=some u) (_ : ob j=none) (aj : oa j=some v) :
      realAbs (axisDefect (W t) i j)≤C*(s t*s t)*(K-dot (ZA t v) (Y t u)) := by
    obtain ⟨Aj,act,_⟩ := opl v j aj
    have H := sharp t i j (by rw [obEq i u bi,Aj];exact Ne.symm (notB v u act))
    rw [obEq i u bi,Aj,dot_comm (Z t (B u))] at H
    simp only [ZA,pairSingletonRawAtoms,maskOwnerSource,act,ite_true,Y]
    have M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Cg (mul_nonneg (s0 t) (s0 t)))
      (show 0≤K-dot (Z t (lab v)) (Z t (B u)) by have H:=cap t _ _ (gl v) (labBg u) (notB v u act);grind only)
    exact le_trans H M
  have axisA t i j k (_ : ob i=none) (O : oa i=some k) :
      realAbs (dot (W t i) (Y t j))≤C*s t*(K-dot (ZA t k) (Y t j)) := by
    obtain ⟨Ai,act,_⟩ := opl k i O
    have H := rowAxis t i (B j) (labBg j) (by rw [Ai];exact notB k j act)
    rw [Ai] at H
    simp only [ZA,pairSingletonRawAtoms,maskOwnerSource,act,ite_true,Y]
    have M := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Cs (s0 t))
      (show 0≤K-dot (Z t (lab k)) (Z t (B j)) by have H:=cap t _ _ (gl k) (labBg j) (notB k j act);grind only)
    exact le_trans H M
  have freeY t i j (hb : ob i=none) (ha : oa i=none) : realAbs (z t j*dot (W t i) (Y t j))≤C := by
    rw [site_abs_mul_nonnegative _ _ (le_of_lt (zp t j))]
    have H := cy t (B j) (labBg j) i
    change realAbs (dot (Y t j) (W t i))≤(Q*s t)*centroidRawProfile (Y t j)*centroidRawProfile (Z t (o i)) at H
    rw [dot_comm (Y t j),←nz t j,←nb t i] at H
    have X := mul_le_mul_of_nonneg_left H (le_of_lt (zp t j))
    have P := div_mul_cancel (a:=1) (show z t j≠0 by have H:=zp t j;grind only)
    have Y := realAbs_bounds (s t)
    have sJ : s t≤J := by have H:=Jb t;grind only
    have VN := mul_le_mul_of_nonneg_left (absN t i hb ha) (mul_nonneg Q0 (s0 t))
    have V := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sJ Q0) (le_of_lt Mp)
    calc
      _ ≤ z t j*((Q*s t)*(1/z t j)*(1/b t i)) := X
      _ = (Q*s t)*(1/b t i) := by grind only
      _ ≤ (Q*s t)*M := VN
      _ ≤ Q*J*M := V
      _ ≤ _ := Cf
  have ownC t i j (hb : ob i=none) (ha : oa i=some j) :
      realAbs (projectionCoefficients (W t) (hw t) (coordinates (ZA t) (θ t)) i)≤eps t*(θ t j/s t) := by
    rw [θEq];exact ownx' t i j hb ha
  have freeC t i (hb : ob i=none) (ha : oa i=none) :
      realAbs (projectionCoefficients (W t) (hw t) (coordinates (ZA t) (θ t)) i)≤eps t := by
    rw [θEq];exact freex t i hb ha
  constructor
  · obtain ⟨J,e,a,e0,a0,eL,aL,T⟩ := coupled_physical_owner_normalized_deficit_charge W hw ZA Y oa ob θ b z s eps K C
      sp sL ep0 epL C0 bp zp bL t0 tm bEq capY coarse' axisB cross axisA coarseY freeN freeY ownC freeC
    refine ⟨J,e,a,e0,a0,eL,aL,fun t i=>?_⟩
    have Hr := T t i
    dsimp only [Y] at Hr
    rw [θEq] at Hr
    have E : z (t+J) i*(K-dot (U (t+J)) (Z (t+J) (B i)))-
        z (t+J) i*(K-dot (p (t+J)) (bProj (t+J) i))=
        -(z (t+J) i*(dot (U (t+J)) (Z (t+J) (B i))-dot (p (t+J)) (bProj (t+J) i))) := by grind only
    change realAbs (z (t+J) i*(K-dot (U (t+J)) (Z (t+J) (B i)))-
        z (t+J) i*(K-dot (p (t+J)) (bProj (t+J) i)))≤_ at Hr
    rw [E] at Hr
    have F (w : R) : realAbs (-w)=realAbs w := by unfold realAbs;split <;> split <;> grind only
    rwa [F] at Hr
  · intro κ L k0 kL gap r hr
    have gap' i : RealConverges (fun t=>κ t*(s t*(K-dot (coordinates (ZA t) (θ t)) (Y t i)))) 0 := by
      simpa only [θEq] using gap i
    have P := physical_scaled_inactive_unit_coefficients_of_small_deficits W hw ZA Y oa ob θ b s eps κ K C L
      sp sL ep0 epL k0 kL C0 bp bL t0 tm capY coarse' axisB cross freeN gap' ownC freeC r hr
    simpa only [θEq] using P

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
