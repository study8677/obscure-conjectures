import AWGNAugmentedSpan
import OrderedFieldSingularSeed

namespace AwgnCompletion
open AwgnFieldProjection (VectorBlock OriginData IndexedRank SingularSeed countSites gathered coordinates
  CoordinateIndependent joinVectors dot dot_comm finSum origin_mem_recovers orthogonal_to_gathered
  orthog_blocks_comm orthogBlocks)
local notation "R" => RatCompletion

theorem fold_perm {α : Type} (f : α→R) {L M : List α} (h : L.Perm M) :
    (L.map f).foldr (·+·) 0=(M.map f).foldr (·+·) 0 := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [List.map_cons,List.foldr_cons,ih]
  | swap a b Q => simp only [List.map_cons,List.foldr_cons]; grind
  | trans h j H J => exact H.trans J

theorem list_indices_join {m a b : Nat} (ix : Fin a→Fin m) (iy : Fin b→Fin m) :
    List.ofFn (Fin.addCases ix iy)=List.ofFn ix++List.ofFn iy := by
  rw [List.ofFn_add]
  simp only [Fin.addCases_right]
  congr 2
  funext i
  have E : Fin.castLE (Nat.le_add_right a b) i=Fin.castAdd b i := rfl
  rw [E,Fin.addCases_left]

def seedIx {m d : Nat} {V0 : Fin m→Fin d→R} {L} {O : OriginData V0 L}
    {C : IndexedRank V0 O} (S : SingularSeed C) :
    Fin (countSites (S.head::S.rest)+S.free.length)→Fin m :=
  Fin.addCases S.selected.orderedIx S.free.get

theorem seedIx_left {m d : Nat} {V0 : Fin m→Fin d→R} {L} {O : OriginData V0 L}
    {C : IndexedRank V0 O} (S : SingularSeed C) (i : Fin (countSites (S.head::S.rest))) :
    seedIx S (Fin.castAdd S.free.length i)=S.selected.orderedIx i := by
  unfold seedIx
  rw [Fin.addCases_left]

theorem seedIx_right {m d : Nat} {V0 : Fin m→Fin d→R} {L} {O : OriginData V0 L}
    {C : IndexedRank V0 O} (S : SingularSeed C) (i : Fin S.free.length) :
    seedIx S (Fin.natAdd (countSites (S.head::S.rest)) i)=S.free.get i := by
  unfold seedIx
  rw [Fin.addCases_right]

theorem seedIx_perm {m d : Nat} {V0 : Fin m→Fin d→R} {L} {O : OriginData V0 L}
    {C : IndexedRank V0 O} (S : SingularSeed C) :
    (List.ofFn (seedIx S)).Perm C.singularOrigins.flatten := by
  unfold seedIx
  rw [list_indices_join,S.selected.orderedIx_list]
  have E : List.ofFn S.free.get=S.free := List.ofFn_getElem
  rw [E]
  exact S.noIndexLoss

theorem seed_selected_augmented_independent {m d : Nat} {V0 : Fin m→Fin d→R} {L}
    {O : OriginData V0 L} {C : IndexedRank V0 O} (S : SingularSeed C) :
    CoordinateIndependent (fun i=>atHeight 1 (V0 (S.selected.orderedIx i))) := by
  have H := augment_one_singular_block_plus_independent_tail S.head.vector (gathered S.rest)
    S.w S.sumOne S.restIndependent S.crossOrthogonal S.unique
  have E : ∀ i,joinVectors S.head.vector (gathered S.rest) i=V0 (S.selected.orderedIx i) :=
    S.selected.orderedIx_gathered
  simp only [E] at H
  exact H

theorem singular_original_orthogonal_regular {m d : Nat} {V0 : Fin m→Fin d→R} {L}
    {O : OriginData V0 L} (C : IndexedRank V0 O) (ho : L.Pairwise orthogBlocks)
    (i : Fin m) (hi : i∈C.singularOrigins.flatten) :
    ∀ j,dot (V0 (C.regularOrigins.orderedIx j)) (V0 i)=0 := by
  obtain ⟨b,hb,k,hk⟩ := origin_mem_recovers C.singularOrigins i hi
  intro j
  rw [←C.regularOrigins.orderedIx_gathered j,←hk,dot_comm]
  exact orthogonal_to_gathered b C.regularBlocks (fun a ha=>
    orthog_blocks_comm ((C.split_orthogonality ho).2.2 a ha b hb)) k j

theorem physical_seed_dimension {m d k : Nat} {V0 : Fin m→Fin d→R} {L}
    {O : OriginData V0 L} {C : IndexedRank V0 O}
    (S : SingularSeed C) (hL : countSites L=d+k) (hK : C.singularCount=k) :
    d=countSites C.regularBlocks+countSites (S.head::S.rest)-1 := by
  have J := C.split_cardinalities.1
  have K := S.selectedCount
  omega

theorem physical_first_branch_affine_lift {m d k : Nat} {V0 : Fin m→Fin d→R} {L}
    {O : OriginData V0 L} (C : IndexedRank V0 O) (S : SingularSeed C)
    (hL : countSites L=d+k) (hK : C.singularCount=k) (ho : L.Pairwise orthogBlocks)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V0 i j))
    (g0 : Fin m→R)
    (hMass : (C.singularOrigins.flatten.map g0).foldr (·+·) 0=0)
    (hDep : ∀ j,(C.singularOrigins.flatten.map (fun i=>g0 i*V0 i j)).foldr (·+·) 0=0) :
    ∃ g : Nat→Fin (countSites (S.head::S.rest)+S.free.length)→R,
      (∀ i,RealConverges (fun t=>g t i) (g0 (seedIx S i))) ∧
      ∃ N,∀ t,N≤t→finSum (g t)=0 ∧
        ∀ j,coordinates (fun i=>movingResidual (fun t j=>X t (C.regularOrigins.orderedIx j))
          (fun t=>X t (seedIx S i)) t) (g t) j=0 := by
  let l := countSites C.regularBlocks
  let b := countSites (S.head::S.rest)
  let f := S.free.length
  let B : Nat→Fin b→Fin d→R := fun t i=>X t (S.selected.orderedIx i)
  let U : Nat→Fin f→Fin d→R := fun t i=>X t (S.free.get i)
  let W : Nat→Fin l→Fin d→R := fun t i=>X t (C.regularOrigins.orderedIx i)
  let B0 : Fin b→Fin d→R := fun i=>V0 (S.selected.orderedIx i)
  let U0 : Fin f→Fin d→R := fun i=>V0 (S.free.get i)
  let W0 : Fin l→Fin d→R := fun i=>V0 (C.regularOrigins.orderedIx i)
  let c : Fin (b+f)→R := fun i=>g0 (seedIx S i)
  have hl : d=l+b-1 := physical_seed_dimension S hL hK
  have hb : 0<b := by change 0<countSites (S.head::S.rest);rw [S.selectedCount];omega
  have hI : CoordinateIndependent W0 := by
    have H := (C.split_kept_independence ho).1
    have E : ∀ i,gathered C.regularBlocks i=W0 i := C.regularOrigins.orderedIx_gathered
    rw [show W0=gathered C.regularBlocks from (funext E).symm]
    exact H
  have P := seedIx_perm S
  have hm : finSum c=0 := by
    unfold finSum c
    change (List.ofFn (g0 ∘ seedIx S)).foldr (·+·) 0=0
    rw [←List.map_ofFn (f:=seedIx S) (g:=g0)]
    exact (fold_perm g0 P).trans hMass
  have E iu : joinVectors B0 U0 iu=V0 (seedIx S iu) := by
    refine Fin.addCases (fun i=>?_) (fun i=>?_) iu
    · rw [show seedIx S (Fin.castAdd f i)=S.selected.orderedIx i from seedIx_left S i]
      simp only [joinVectors,Fin.addCases_left,B0]
    · rw [show seedIx S (Fin.natAdd b i)=S.free.get i from seedIx_right S i]
      simp only [joinVectors,Fin.addCases_right,U0]
  have hd j : coordinates (joinVectors B0 U0) c j=0 := by
    unfold coordinates finSum c
    simp only [E]
    change (List.ofFn ((fun i=>g0 i*V0 i j) ∘ seedIx S)).foldr (·+·) 0=0
    rw [←List.map_ofFn (f:=seedIx S) (g:=fun i=>g0 i*V0 i j)]
    exact (fold_perm _ P).trans (hDep j)
  have hbo i j : dot (W0 j) (B0 i)=0 := by
    apply singular_original_orthogonal_regular C ho
    apply P.subset
    exact List.mem_ofFn.mpr ⟨Fin.castAdd f i,seedIx_left S i⟩
  have huo i j : dot (W0 j) (U0 i)=0 := by
    apply singular_original_orthogonal_regular C ho
    apply P.subset
    exact List.mem_ofFn.mpr ⟨Fin.natAdd b i,seedIx_right S i⟩
  obtain ⟨g,gl,N,hN⟩ := lift_projected_code_dependence hl B U W B0 U0 W0 c hb
    (seed_selected_augmented_independent S) hI
    (fun i=>hX (S.selected.orderedIx i)) (fun i=>hX (S.free.get i))
    (fun i=>hX (C.regularOrigins.orderedIx i)) hbo huo hm hd
  refine ⟨g,gl,N,fun t ht=>⟨(hN t ht).1,fun j=>?_⟩⟩
  have H := (hN t ht).2 j
  have H' : joinVectors (fun i=>movingResidual W (fun t=>B t i) t)
      (fun i=>movingResidual W (fun t=>U t i) t) =
        fun i=>movingResidual W (fun t=>X t (seedIx S i)) t := by
    funext i
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · rw [show seedIx S (Fin.castAdd f i)=S.selected.orderedIx i from seedIx_left S i]
      simp only [joinVectors,Fin.addCases_left,B]
    · rw [show seedIx S (Fin.natAdd b i)=S.free.get i from seedIx_right S i]
      simp only [joinVectors,Fin.addCases_right,U]
  rw [H'] at H
  exact H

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
