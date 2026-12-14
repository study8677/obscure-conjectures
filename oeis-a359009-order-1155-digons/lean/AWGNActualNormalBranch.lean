import AWGNActualAffineBranch
import AWGNMovingNormal

namespace AwgnCompletion
open AwgnFieldProjection (OriginData IndexedRank VectorBlock countSites gathered coordinates
  CoordinateIndependent joinVectors dot dot_comm dot_sub orthogBlocks)
local notation "R" => RatCompletion

noncomputable def diffVector {m d : Nat} {V : Fin m→Fin d→R} {L} {O : OriginData V L} :
    (C : IndexedRank V O)→(Fin m→Fin d→R)→Fin (countSites C.singularTails)→Fin d→R
  | .nil, _ => Fin.elim0
  | .cons (.regular ..) rest, X => diffVector rest X
  | .cons (ix := ix) (.singular ..) rest, X =>
    joinVectors (fun i j=>X (ix i.succ) j-X (ix 0) j) (diffVector rest X)

theorem diff_vector_orthogonal_of_sites {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (X : Fin m→Fin d→R) (x : Fin d→R)
    (h : ∀ i∈C.singularOrigins.flatten,dot x (X i)=0) :
    ∀ j,dot x (diffVector C X j)=0 := by
  induction C with
  | nil => exact fun j=>Fin.elim0 j
  | @cons B L ix hx tail K C ih =>
    cases K with
    | regular => exact ih h
    | @singular n U q hp hm hd hu ht =>
      intro j
      change dot x (joinVectors (fun (i : Fin n) z=>X (ix i.succ) z-X (ix 0) z)
        (diffVector C X) j)=0
      refine Fin.addCases (fun i : Fin n=>?_) (fun i=>?_) j
      · simp only [AwgnFieldProjection.BlockRank.kept,joinVectors,Fin.addCases_left,dot_sub]
        have H u : dot x (X (ix u))=0 := h _ (List.mem_append.mpr
          (Or.inl (List.mem_ofFn.mpr ⟨u,rfl⟩)))
        rw [H i.succ,H 0]
        grind
      · simp only [AwgnFieldProjection.BlockRank.kept,joinVectors,Fin.addCases_right]
        exact ih (fun u hu=>h u (List.mem_append.mpr (Or.inr hu))) i

theorem diff_vector_independent {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (ho : L.Pairwise orthogBlocks) :
    CoordinateIndependent (diffVector C V) := by
  induction C with
  | nil => exact fun _ _ i=>Fin.elim0 i
  | @cons B L ix hx tail K C ih =>
    obtain ⟨H,J⟩ := List.pairwise_cons.mp ho
    cases K with
    | regular => exact ih J
    | @singular n U q hp hm hd hu ht =>
      let D : Fin n→Fin d→R := fun i j=>V (ix i.succ) j-V (ix 0) j
      have E : D=affineDifferences U := by
        funext i j
        change V (ix i.succ) j-V (ix 0) j=U i.succ j-U 0 j
        have H u : U u=V (ix u) := hx u
        rw [H i.succ,H 0]
      change CoordinateIndependent (joinVectors D (diffVector C V))
      apply AwgnFieldProjection.independent_orthogonal_join
      · rw [E]
        exact affine_differences_independent U q hm hu
      · exact ih J
      · intro i
        apply diff_vector_orthogonal_of_sites C V (D i)
        intro l hl
        obtain ⟨b,hb,j,hj⟩ := AwgnFieldProjection.origin_mem_recovers C.singularOrigins l hl
        have HB := H b (C.singular_whole_subset hb)
        rw [E]
        unfold affineDifferences
        rw [←hj,dot_comm,dot_sub,dot_comm (b.vector j) (U i.succ),
          dot_comm (b.vector j) (U 0),HB i.succ j,HB 0 j]
        grind

theorem limit_diff_vector {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O) (X : Nat→Fin m→Fin d→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) :
    ∀ i j,RealConverges (fun t=>diffVector C (X t) i j) (diffVector C V i j) := by
  induction C with
  | nil => exact fun i=>Fin.elim0 i
  | @cons B L ix hx tail K C ih =>
    cases K with
    | regular => exact ih
    | @singular n U q hp hm hd hu ht =>
      intro i j
      let Z := fun (Y : Fin m→Fin d→R) (i : Fin n) z=>Y (ix i.succ) z-Y (ix 0) z
      change RealConverges (fun t=>joinVectors (Z (X t)) (diffVector C (X t)) i j)
        (joinVectors (Z V) (diffVector C V) i j)
      refine Fin.addCases (fun k : Fin n=>?_) (fun k=>?_) i
      · simpa only [AwgnFieldProjection.BlockRank.kept,joinVectors,Fin.addCases_left,Z] using limit_sub _ _ _ _ (hX (ix k.succ) j) (hX (ix 0) j)
      · simpa only [AwgnFieldProjection.BlockRank.kept,joinVectors,Fin.addCases_right] using ih k j

theorem indexed_second_branch_rank {m d k : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hL : countSites L=d+k) (h : C.singularCount=k+1) :
    d=countSites C.regularBlocks+countSites C.singularTails+1 := by
  have H := C.split_cardinalities.1
  omega

theorem physical_second_branch_normal {m d k : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hL : countSites L=d+k) (h : C.singularCount=k+1) (ho : L.Pairwise orthogBlocks)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) :
    let W := fun t i=>X t (C.regularOrigins.orderedIx i)
    let D := fun t=>diffVector C (fun i=>movingResidual W (fun t=>X t i) t)
    ∃ z : Nat→Fin d→R,∃ z0 : Fin d→R,
      (∃ j,z0 j≠0) ∧ (∀ j,RealConverges (fun t=>z t j) (z0 j)) ∧
      ∃ N,∀ t,N≤t→(∀ i,dot (W t i) (z t)=0) ∧ (∀ i,dot (D t i) (z t)=0) ∧
        0<dot (z t) (z t) ∧ ∀ x,(∀ i,dot (W t i) x=0) → (∀ i,dot (D t i) x=0) →
          ∃ δ:R,∀ j,x j=δ*z t j := by
  intro W D
  let W0 := fun i=>V (C.regularOrigins.orderedIx i)
  let D0 := diffVector C V
  let J := fun t=>joinVectors (W t) (D t)
  let J0 := joinVectors W0 D0
  have hW : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j) :=
    fun i=>hX (C.regularOrigins.orderedIx i)
  have hiW : CoordinateIndependent W0 := by
    rw [show W0=gathered C.regularBlocks from (funext C.regularOrigins.orderedIx_gathered).symm]
    exact (C.split_kept_independence ho).1
  have hWDo : ∀ i j,dot (W0 i) (D0 j)=0 := by
    intro i
    apply diff_vector_orthogonal_of_sites C V
    exact fun l hl=>singular_original_orthogonal_regular C ho l hl i
  have hiJ : CoordinateIndependent J0 :=
    AwgnFieldProjection.independent_orthogonal_join W0 D0 hiW (diff_vector_independent C ho) hWDo
  have hD : ∀ i j,RealConverges (fun t=>D t i j) (D0 i j) := by
    -- Only singular sites are known to be limiting-orthogonal. Replace the others before applying the limit.
    classical
    let Y : Nat→Fin m→Fin d→R := fun t i=>
      if i∈C.singularOrigins.flatten then movingResidual W (fun t=>X t i) t else V i
    have hY i j : RealConverges (fun t=>Y t i j) (V i j) := by
      by_cases H : i∈C.singularOrigins.flatten
      · simpa [Y,H] using moving_residual_limit W W0 (fun t=>X t i) (V i) hiW hW
          (hX i) (singular_original_orthogonal_regular C ho i H) j
      · simpa [Y,H] using limit_const (V i j)
    have congrDiff {q e : Nat} {v : Fin q→Fin e→R} {Z} {orig : OriginData v Z}
        (S : IndexedRank v orig) (A B : Fin q→Fin e→R)
        (eq : ∀ i∈S.singularOrigins.flatten,A i=B i) : diffVector S A=diffVector S B := by
      induction S with
      | nil => funext i; exact Fin.elim0 i
      | @cons head tail ix hx orig K S ih =>
        cases K with
        | regular => exact ih eq
        | @singular n u q hp hm hd hu ht =>
          have hT := ih (fun i hi=>eq i (List.mem_append.mpr (Or.inr hi)))
          have hB i : A (ix i)=B (ix i) := eq _ (List.mem_append.mpr
            (Or.inl (List.mem_ofFn.mpr ⟨i,rfl⟩)))
          have E : (fun (i : Fin n) j=>A (ix i.succ) j-A (ix 0) j) =
              (fun (i : Fin n) j=>B (ix i.succ) j-B (ix 0) j) := by
            funext i j; rw [hB i.succ,hB 0]
          change joinVectors (fun (i : Fin n) j=>A (ix i.succ) j-A (ix 0) j) (diffVector S A)=
            joinVectors (fun (i : Fin n) j=>B (ix i.succ) j-B (ix 0) j) (diffVector S B)
          rw [E,hT]
    have G t : diffVector C (Y t)=D t := by
      apply congrDiff
      intro i hi
      simp [Y,hi]
    intro i j
    have H := limit_diff_vector C Y hY i j
    have E : (fun t=>diffVector C (Y t) i j)=(fun t=>D t i j) := funext (fun t=>congrFun (congrFun (G t) i) j)
    rwa [E] at H
  have hJ : ∀ i j,RealConverges (fun t=>J t i j) (J0 i j) := by
    intro i j
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [J,J0,joinVectors,Fin.addCases_left] using hW i j
    · simpa only [J,J0,joinVectors,Fin.addCases_right] using hD i j
  have aux {a e : Nat} (hd : e=a+1)
      (A : Nat→Fin a→Fin e→R) (A0 : Fin a→Fin e→R)
      (hi : CoordinateIndependent A0)
      (hA : ∀ i j,RealConverges (fun t=>A t i j) (A0 i j)) :
      ∃ z : Nat→Fin e→R,∃ z0 : Fin e→R,
        (∃ j,z0 j≠0) ∧ (∀ j,RealConverges (fun t=>z t j) (z0 j)) ∧
        ∃ N,∀ t,N≤t→(∀ i,dot (A t i) (z t)=0) ∧ 0<dot (z t) (z t) ∧
          ∀ x,(∀ i,dot (A t i) x=0)→∃ δ:R,∀ j,x j=δ*z t j := by
    subst e
    exact moving_normal_exists A A0 hi hA
  obtain ⟨z,z0,hn,hz,N,hN⟩ := aux (indexed_second_branch_rank C hL h) J J0 hiJ hJ
  refine ⟨z,z0,hn,hz,N,fun t ht=>?_⟩
  obtain ⟨o,hnorm,rep⟩ := hN t ht
  refine ⟨fun i=>?_,fun i=>?_,hnorm,fun x hWa hDa=>?_⟩
  · simpa only [J,joinVectors,Fin.addCases_left] using o (Fin.castAdd (countSites C.singularTails) i)
  · simpa only [J,joinVectors,Fin.addCases_right] using o (Fin.natAdd (countSites C.regularBlocks) i)
  · apply rep x
    intro i
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [J,joinVectors,Fin.addCases_left] using hWa i
    · simpa only [J,joinVectors,Fin.addCases_right] using hDa i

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
