import AWGNRelationLift

namespace AwgnCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors join_coordinates dot_add_right finSum_zero finSum finSum_succ finSum_scale)
local notation "R" => RatCompletion

def atHeight {d : Nat} (h : R) (v : Fin d→R) : Fin (d+1)→R := Fin.cases h v

theorem at_height_zero_dot {d : Nat} (a : R) (v w : Fin d→R) :
    dot (atHeight a v) (atHeight 0 w)=dot v w := by
  unfold dot atHeight
  rw [finSum_succ]
  simp only [Fin.cases_zero,Fin.cases_succ,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_add]

theorem coordinates_at_height_succ {m d : Nat} (V : Fin m→Fin d→R)
    (h : Fin m→R) (c : Fin m→R) (j : Fin d) :
    coordinates (fun i=>atHeight (h i) (V i)) c j.succ=coordinates V c j := by
  rfl

theorem coordinates_at_height_one_zero {m d : Nat} (V : Fin m→Fin d→R)
    (c : Fin m→R) : coordinates (fun i=>atHeight 1 (V i)) c 0=finSum c := by
  unfold coordinates atHeight
  simp only [Fin.cases_zero]
  congr
  funext i
  grind

theorem independent_at_height_zero {m d : Nat} (V : Fin m→Fin d→R)
    (h : CoordinateIndependent V) : CoordinateIndependent (fun i=>atHeight 0 (V i)) := by
  intro c hc
  apply h c
  intro j
  exact hc j.succ

theorem augmented_independent_of_unique_relation {m d : Nat}
    (V : Fin m→Fin d→R) (q : Fin m→R) (hq : finSum q=1)
    (hnull : ∀ c,(∀ j,coordinates V c j=0) → ∃ a,∀ i,c i=a*q i) :
    CoordinateIndependent (fun i=>atHeight 1 (V i)) := by
  intro c hc i
  obtain ⟨a,ha⟩ := hnull c (fun j=>hc j.succ)
  have E : c=fun i=>a*q i := funext ha
  have H : coordinates (fun i=>atHeight 1 (V i)) c 0=0 := hc 0
  rw [coordinates_at_height_one_zero,E,finSum_scale,hq] at H
  have J := ha i
  grind

theorem limit_at_height {m d : Nat} (V : Nat→Fin m→Fin d→R)
    (V0 : Fin m→Fin d→R) (a : R)
    (hV : ∀ i j,RealConverges (fun t=>V t i j) (V0 i j)) :
    ∀ i j,RealConverges (fun t=>atHeight a (V t i) j) (atHeight a (V0 i) j) := by
  intro i j
  exact Fin.cases (limit_const a) (fun j=>hV i j) j

theorem lift_augmented_dependence {m k l d : Nat} (hDim : d=l+m-1)
    (B : Nat→Fin m→Fin d→R) (F : Nat→Fin k→Fin d→R) (W : Nat→Fin l→Fin d→R)
    (B0 : Fin m→Fin d→R) (F0 : Fin k→Fin d→R) (W0 : Fin l→Fin d→R)
    (c : Fin (m+k)→R)
    (hM : 0<m)
    (hB0 : CoordinateIndependent (fun i=>atHeight 1 (B0 i)))
    (hW0 : CoordinateIndependent W0)
    (hB : ∀ i j,RealConverges (fun t=>B t i j) (B0 i j))
    (hF : ∀ i j,RealConverges (fun t=>F t i j) (F0 i j))
    (hW : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (horth : ∃ N,∀ t,N≤t→(∀ i j,dot (B t i) (W t j)=0) ∧ (∀ i j,dot (F t i) (W t j)=0))
    (hcSum : finSum c=0) (hcVec : ∀ j,coordinates (joinVectors B0 F0) c j=0) :
    ∃ g : Nat→Fin (m+k)→R,
      (∀ i,RealConverges (fun t=>g t i) (c i)) ∧
      ∃ N,∀ t,N≤t→finSum (g t)=0 ∧ ∀ j,coordinates (joinVectors (B t) (F t)) (g t) j=0 := by
  -- The equality permits casting the augmented ambient space to the sum of the list sizes.
  have hDim' : d+1=m+l := by omega
  -- The construction is stated in the original augmented coordinate space and transported below.
  let B' := fun t i=>atHeight 1 (B t i)
  let F' := fun t i=>atHeight 1 (F t i)
  let W' := fun t i=>atHeight 0 (W t i)
  let B0' := fun i=>atHeight 1 (B0 i)
  let F0' := fun i=>atHeight 1 (F0 i)
  let W0' := fun i=>atHeight 0 (W0 i)
  have hB' := limit_at_height B B0 1 hB
  have hF' := limit_at_height F F0 1 hF
  have hW' := limit_at_height W W0 0 hW
  have hW0' := independent_at_height_zero W0 hW0
  have aux {a b n : Nat} (h : n=a+b)
      (A : Nat→Fin a→Fin n→R) (Z : Nat→Fin b→Fin n→R)
      (A0 : Fin a→Fin n→R) (Z0 : Fin b→Fin n→R)
      (iA : CoordinateIndependent A0) (iZ : CoordinateIndependent Z0)
      (lA : ∀ i j,RealConverges (fun t=>A t i j) (A0 i j))
      (lZ : ∀ i j,RealConverges (fun t=>Z t i j) (Z0 i j))
      (o : ∃ N,∀ t,N≤t→∀ i j,dot (A t i) (Z t j)=0) :
      ∃ N,∀ t,N≤t→∀ x,(∀ j,dot (Z t j) x=0)→∃ c,coordinates (A t) c=x := by
    subst n
    exact moving_complement_basis_spans A Z A0 Z0 iA iZ lA lZ o
  obtain ⟨No,hNo⟩ := horth
  have ho : ∃ N,∀ t,N≤t→∀ i j,dot (B' t i) (W' t j)=0 :=
    ⟨No,fun t ht i j=>(at_height_zero_dot 1 _ _).trans ((hNo t ht).1 i j)⟩
  obtain ⟨Ns,hNs⟩ := aux hDim' B' W' B0' W0' hB0 hW0' hB' hW' ho
  let u := fun t j=> -coordinates (F' t) (fun i=>c (Fin.natAdd m i)) j
  have hs : ∃ N,∀ t,N≤t→∃ a,coordinates (B' t) a=u t := by
    refine ⟨Ns+No, fun t ht=>hNs t (by omega) (u t) (fun j=>?_ )⟩
    have hh : dot (W' t j) (coordinates (F' t) (fun i=>c (Fin.natAdd m i)))=0 := by
      rw [AwgnFieldProjection.dot_coordinates]
      have H : ∀ i,dot (W' t j) (F' t i)=0 := fun i=>
        (dot_comm _ _).trans ((at_height_zero_dot 1 _ _).trans ((hNo t (by omega)).2 i j))
      simp only [H,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
    have E : u t=fun j=>(0:R)-coordinates (F' t) (fun i=>c (Fin.natAdd m i)) j := by
      funext j
      dsimp [u]
      grind
    rw [E,AwgnFieldProjection.dot_sub,AwgnFieldProjection.dot_zero_right,hh]
    grind
  have hj0 : joinVectors B0' F0'=fun i=>atHeight 1 (joinVectors B0 F0 i) := by
    funext i
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i <;>
      simp [joinVectors,B0',F0']
  have hj t : joinVectors (B' t) (F' t)=fun i=>atHeight 1 (joinVectors (B t) (F t) i) := by
    funext i
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i <;>
      simp [joinVectors,B',F']
  have hc : ∀ j,coordinates (joinVectors B0' F0') c j=0 := by
    rw [hj0]
    intro j
    exact Fin.cases ((coordinates_at_height_one_zero _ _).trans hcSum) (fun j=>hcVec j) j
  have gl := lifted_relation_limit B' F' B0' F0' c hB0 hB' hF' hc
  obtain ⟨Ng,Hg⟩ := lifted_relation_eventually_exact B' F' B0' c hB0 hB' hs
  refine ⟨liftedRelation B' F' c,gl,Ng,fun t ht=>?_⟩
  have H := Hg t ht
  rw [hj t] at H
  exact ⟨(coordinates_at_height_one_zero _ _).symm.trans (H 0), fun j=>H j.succ⟩

theorem unique_relation_with_orthogonal_independent_tail {m k d : Nat}
    (V : Fin m→Fin d→R) (W : Fin k→Fin d→R) (q : Fin m→R)
    (hW : CoordinateIndependent W) (hVW : ∀ i j,dot (V i) (W j)=0)
    (hnull : ∀ c,(∀ j,coordinates V c j=0) → ∃ a,∀ i,c i=a*q i) :
    ∀ c,(∀ j,coordinates (joinVectors V W) c j=0) →
      ∃ a,∀ i,c i=a*(Fin.addCases q (fun _=>0) i) := by
  intro c hc
  let u : Fin m→R := fun i=>c (Fin.castAdd k i)
  let v : Fin k→R := fun i=>c (Fin.natAdd m i)
  have he : (fun j=>coordinates V u j+coordinates W v j)=(fun _=>0) := by
    funext j
    have H := hc j
    rw [join_coordinates] at H
    exact H
  have ho := AwgnFieldProjection.linear_parts_orthogonal V W u v hVW
  have hv : dot (coordinates W v) (coordinates W v)=0 := by
    have H := congrArg (dot (coordinates W v)) he
    rw [dot_add_right,dot_comm (coordinates W v) (coordinates V u),ho,
      AwgnFieldProjection.dot_zero_right,AwgnFieldToolkit.zero_add] at H
    exact H
  have hv0 := AwgnFieldProjection.dot_self_eq_zero _ hv
  have hz := hW v hv0
  have hu0 j : coordinates V u j=0 := by
    have H := congrFun he j
    change coordinates V u j+coordinates W v j=0 at H
    rw [hv0 j] at H
    grind
  obtain ⟨a,ha⟩ := hnull u hu0
  refine ⟨a,fun i=>?_⟩
  refine Fin.addCases (fun i=>?_) (fun i=>?_) i
  · simpa only [Fin.addCases_left] using ha i
  · rw [Fin.addCases_right,AwgnFieldToolkit.mul_zero]
    exact hz i

theorem normalized_join_with_zero {m k : Nat} (q : Fin m→R) (hq : finSum q=1) :
    finSum (Fin.addCases q (fun _ : Fin k=> (0:R)))=1 := by
  rw [AwgnFieldProjection.finSum_partition]
  simp only [Fin.addCases_left,Fin.addCases_right,finSum_zero,AwgnFieldToolkit.add_zero,hq]

theorem augment_one_singular_block_plus_independent_tail {m k d : Nat}
    (V : Fin m→Fin d→R) (W : Fin k→Fin d→R) (q : Fin m→R)
    (hq : finSum q=1) (hW : CoordinateIndependent W)
    (ho : ∀ i j,dot (V i) (W j)=0)
    (hn : ∀ c,(∀ j,coordinates V c j=0) → ∃ a,∀ i,c i=a*q i) :
    CoordinateIndependent (fun i=>atHeight 1 (joinVectors V W i)) :=
  augmented_independent_of_unique_relation _ _ (normalized_join_with_zero q hq)
    (unique_relation_with_orthogonal_independent_tail V W q hW ho hn)

theorem lift_projected_code_dependence {m k l d : Nat} (hDim : d=l+m-1)
    (B : Nat→Fin m→Fin d→R) (F : Nat→Fin k→Fin d→R) (W : Nat→Fin l→Fin d→R)
    (B0 : Fin m→Fin d→R) (F0 : Fin k→Fin d→R) (W0 : Fin l→Fin d→R)
    (c : Fin (m+k)→R)
    (hM : 0<m)
    (hB0 : CoordinateIndependent (fun i=>atHeight 1 (B0 i)))
    (hW0 : CoordinateIndependent W0)
    (hB : ∀ i j,RealConverges (fun t=>B t i j) (B0 i j))
    (hF : ∀ i j,RealConverges (fun t=>F t i j) (F0 i j))
    (hW : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (horthB : ∀ i j,dot (W0 j) (B0 i)=0)
    (horthF : ∀ i j,dot (W0 j) (F0 i)=0)
    (hcSum : finSum c=0) (hcVec : ∀ j,coordinates (joinVectors B0 F0) c j=0) :
    ∃ g : Nat→Fin (m+k)→R,
      (∀ i,RealConverges (fun t=>g t i) (c i)) ∧
      ∃ N,∀ t,N≤t→finSum (g t)=0 ∧
        ∀ j,coordinates (joinVectors
          (fun i=>movingResidual W (fun t=>B t i) t)
          (fun i=>movingResidual W (fun t=>F t i) t)) (g t) j=0 := by
  apply lift_augmented_dependence hDim _ _ W B0 F0 W0 c hM hB0 hW0 _ _ hW _ hcSum hcVec
  · exact fun i=>moving_residual_limit W W0 (fun t=>B t i) (B0 i) hW0 hW (hB i) (horthB i)
  · exact fun i=>moving_residual_limit W W0 (fun t=>F t i) (F0 i) hW0 hW (hF i) (horthF i)
  · obtain ⟨N,hN⟩ := moving_residual_eventually_orthogonal W W0 hW0 hW
    exact ⟨N,fun t ht=>⟨fun i j=>(dot_comm _ _).trans (hN t ht (fun t=>B t i) j),
      fun i j=>(dot_comm _ _).trans (hN t ht (fun t=>F t i) j)⟩⟩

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
