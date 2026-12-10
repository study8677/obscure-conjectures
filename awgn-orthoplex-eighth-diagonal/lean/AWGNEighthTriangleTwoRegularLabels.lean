import AWGNEighthPairThreeRegularLabels
import AWGNEighthFourSimplexSingletonLabels

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm IndexedRank OriginData orthogBlocks VectorBlock CoordinateIndependent codeGram Walk ConnectedUnitBlock coordinates finSum countSites gathered)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt div_mul_cancel)

theorem indexed_extract_regular_singular_block_with_geometry {m d a b : Nat} {V : Fin m→Fin d→R}
    {L : List (VectorBlock R d)} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (H : L.Pairwise orthogBlocks)
    (A : VectorBlock R d) (SA : C.singularBlocks=[A]) (a2 : A.count=a)
    (b2 : countSites C.regularBlocks=b) :
    ∃ p : Fin a→Fin m,∃ q : Fin b→Fin m,
      (∀ i j,Fin.addCases (motive:=fun _=>Fin m) (m:=a) (n:=b) p q i=Fin.addCases (motive:=fun _=>Fin m) (m:=a) (n:=b) p q j→i=j) ∧
      (¬CoordinateIndependent (fun i=>V (p i))) ∧
      CoordinateIndependent (fun i=>V (q i)) ∧
      (∀ i j,dot (V (p i)) (V (q j))=0) ∧ (∀ i,V (p i)=A.vector (Fin.cast a2.symm i)) := by
  obtain ⟨perm,orth,reg,sing⟩ := indexed_rank_whole_geometry C H
  have t2 : countSites C.singularBlocks=a := by rw [SA];simp [countSites,a2]
  let p := fun i : Fin a=>C.singularOrigins.orderedIx (Fin.cast t2.symm i)
  let q := fun i : Fin b=>C.regularOrigins.orderedIx (Fin.cast b2.symm i)
  have pE i : V (p i)=gathered C.singularBlocks (Fin.cast t2.symm i) :=
    (C.singularOrigins.orderedIx_gathered _).symm
  have qE i : V (q i)=gathered C.regularBlocks (Fin.cast b2.symm i) :=
    (C.regularOrigins.orderedIx_gathered _).symm
  have singletonG (P : List (VectorBlock R d)) (E : P=[A]) (t2 : countSites P=a) (i : Fin a) :
      gathered P (Fin.cast t2.symm i)=A.vector (Fin.cast a2.symm i) := by
    subst P
    change AwgnFieldProjection.joinVectors A.vector (gathered []) (Fin.cast t2.symm i)=_
    have J : Fin.cast t2.symm i=Fin.castAdd 0 (Fin.cast a2.symm i) := Fin.ext rfl
    exact (congrArg (AwgnFieldProjection.joinVectors A.vector (gathered [])) J).trans (Fin.addCases_left _)
  have pg (i : Fin a) : V (p i)=A.vector (Fin.cast a2.symm i) :=
    (pE i).trans (singletonG _ SA t2 i)
  have pn : ¬ CoordinateIndependent (fun i=>V (p i)) := by
    intro h
    have s := sing A (by rw [SA];simp)
    apply s
    have Z := independent_rows_cast a2 (fun i=>V (p i)) h
    simpa only [pg,Fin.cast_cast,Fin.cast_refl,id] using Z
  have rq : CoordinateIndependent (fun i=>V (q i)) := by
    rw [funext qE]
    exact independent_rows_cast b2.symm _ (AwgnFieldProjection.independent_gathered C.regularBlocks reg (List.pairwise_append.mp orth).1)
  let pq := Fin.addCases (motive:=fun _=>Fin m) (m:=a) (n:=b) p q
  have pp : List.ofFn p=C.singularOrigins.flatten := by
    rw [←C.singularOrigins.orderedIx_list]
    exact ofFn_fin_cast _ _
  have qq : List.ofFn q=C.regularOrigins.flatten := by
    rw [←C.regularOrigins.orderedIx_list]
    exact ofFn_fin_cast _ _
  have pnq : (List.ofFn pq).Nodup := by
    unfold pq
    rw [List.ofFn_add]
    simp only [Fin.addCases_right]
    have E : (fun i : Fin a=>Fin.addCases (motive:=fun _=>Fin m) (m:=a) (n:=b) p q (Fin.castLE (Nat.le_add_right a b) i))=p := by
      funext i
      exact Fin.addCases_left i
    rw [E,pp,qq]
    apply List.Perm.nodup _ (List.nodup_finRange m)
    exact full.symm.trans (perm.trans List.perm_append_comm)
  have pj := injective_ofFn_nodup pq pnq
  have zero i j : dot (V (p i)) (V (q j))=0 := by
    rw [pg,qE]
    have H1 := (List.pairwise_append.mp orth).2.2
    exact AwgnFieldProjection.orthogonal_to_gathered A C.regularBlocks
      (fun b hb=>AwgnFieldProjection.orthog_blocks_comm (H1 b hb A (by rw [SA];simp))) _ _
  exact ⟨p,q,pj,pn,rq,zero,pg⟩

theorem eighth_heavy_triangle_two_regular_labels {m d : Nat}
    (base : List (CentroidBlock m)) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (HH : List (CentroidBlock m)) (Hn : HH.Nodup) (HS : HH⊆base)
    (hz : ∀ B∈HH,ω B=0) (mass : ∀ D∈base,ω D+coordSize (v D)=1)
    (y : Fin HH.length→Fin 4→R) (u : Fin HH.length→R) (up : ∀ i,0<u i)
    (gram : ∀ i j,dot (v (HH.get i)) (v (HH.get j))=dot (y i) (y j))
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L0 : List (VectorBlock R 4)} {O0 : OriginData (fun i j=>y i j/u i) L0}
    (C0 : IndexedRank (fun i j=>y i j/u i) O0)
    (OC : O0.flatten.Perm (List.finRange HH.length)) (conn : ∀ D∈L0,ConnectedUnitBlock D) (OO : L0.Pairwise orthogBlocks)
    (D : VectorBlock R 4) (DA : C0.singularBlocks=[D]) (d3 : D.count=3)
    (b1 : countSites C0.regularBlocks=2) :
    ∃ (A : Fin 3→CentroidBlock m) (B : Fin 2→CentroidBlock m),
      (∀ i,A i∈base) ∧ (∀ i,B i∈base) ∧ (∀ i,ω (A i)=0) ∧ (∀ i,ω (B i)=0) ∧
      Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) A B) ∧
      (∀ i j,dot (v (A i)) (v (B j))=0) ∧
      CoordinateIndependent (fun i=>v (B i)) ∧ (∀ i j,i≠j→dot (v (B i)) (v (B j))≤0) ∧
      ∃ l : Fin 3→R, (∀ i,0<l i) ∧ finSum l=1 ∧ coordinates (fun i=>v (A i)) l=(fun _=>0) ∧
        (∀ c : Fin 3→R,finSum c=0→coordinates (fun i=>v (A i)) c=(fun _=>0)→∀ i,c i=0) ∧
        CoordinateIndependent (fun i : Fin 2=>v (A i.succ)) := by
  obtain ⟨p,q,pq,dep,qi,orth,Pgeom⟩ := indexed_extract_regular_singular_block_with_geometry C0 OC OO D DA d3 b1
  let idx := fun i : Fin HH.length=>HH.get i
  let src : Fin (3+2)→Fin HH.length := Fin.addCases p q
  let A := fun i=>idx (p i)
  let B := fun i=>idx (q i)
  let T := fun i j=>y i j/u i
  have pi i j (E : p i=p j) : i=j := by
    have E' : src (Fin.castAdd 2 i)=src (Fin.castAdd 2 j) := by simpa only [src,Fin.addCases_left] using E
    exact Fin.ext (congrArg (fun k : Fin 5=>k.val) (pq _ _ E'))
  have qj : Function.Injective q := by
    intro i j h
    have E : src (Fin.natAdd 3 i)=src (Fin.natAdd 3 j) := by simpa only [src,Fin.addCases_right] using h
    have q := congrArg Fin.val (pq _ _ E)
    change 3+i.val=3+j.val at q
    exact Fin.ext (by omega)
  have S i : Fin.addCases (motive:=fun _=>CentroidBlock m) A B i=idx (src i) := by
    refine Fin.addCases (m:=3) (n:=2) ?_ ?_ i
    · intro i;simp only [src,A,Fin.addCases_left]
    · intro j;simp only [src,B,Fin.addCases_right]
  have si : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) A B) := by
    intro i j E
    rw [S,S] at E
    exact pq _ _ (nodup_list_get_inj Hn _ _ E)
  have mm i : idx i∈HH := HH.get_mem _
  have sc i : (fun j=>u i*T i j)=y i := by
    funext j
    have J := div_mul_cancel (a:=y i j) (show u i≠0 by have P:=up i;grind only)
    dsimp [T]
    grind only
  have SY i j : dot (v (idx i)) (v (idx j))=(u i*u j)*dot (T i) (T j) := by
    change dot (v (idx i)) (v (idx j))=(u i*u j)*dot (T i) (T j)
    rw [gram,←sc i,←sc j,dot_scale_left_real,dot_scale_right_real]
    grind only
  have AB i j : dot (v (A i)) (v (B j))=0 := by
    change dot (v (idx (p i))) (v (idx (q j)))=0
    rw [SY,orth i j,AwgnFieldToolkit.mul_zero]
  have BI : CoordinateIndependent (fun i=>v (B i)) :=
    independent_scaled_gram_pullback (fun i=>v (B i)) (fun i=>T (q i)) (fun i=>u (q i))
      (fun _=>up _) (fun i j=>SY _ _) qi
  have Boff i j (ne : i≠j) : dot (v (B i)) (v (B j))≤0 := by
    change dot (v (idx (q i))) (v (idx (q j)))≤0
    rw [SY]
    have U := nonac (q i) (q j) (fun h=>ne (qj h))
    have H := mul_nonneg (le_of_lt (mul_pos (up (q i)) (up (q j)))) (show 0≤ -(dot (T (q i)) (T (q j))) by grind only)
    grind only
  have dm : D∈L0 := by
    apply C0.whole_reorder.symm.subset
    rw [DA,List.mem_append]
    exact Or.inr (by simp)
  have cD := (conn D dm).conn
  let cast := fun i : Fin D.count=>Fin.cast d3 i
  have path {i j : Fin D.count} (W : Walk (codeGram D.vector) i j) :
      Walk (codeGram (fun j=>T (p j))) (cast i) (cast j) := by
    induction W with
    | zero => exact Walk.zero
    | @step b c w ne lt ih =>
      apply Walk.step ih
      · intro E
        exact ne (Fin.ext (congrArg (fun j : Fin 3=>j.val) E))
      · have E i : T (p (cast i))=D.vector i := by
          change T (p (Fin.cast d3 i))=D.vector i
          have h : T (p (Fin.cast d3 i))=D.vector (Fin.cast d3.symm (Fin.cast d3 i)) := by
            -- p is the singular origin; recover the labelled vector directly below.
            exact Pgeom (Fin.cast d3 i)
          simpa only [Fin.cast_cast,Fin.cast_refl,id] using h
        change dot (T (p (cast b))) (T (p (cast c)))<0
        rw [E,E]
        exact lt
  have paths i j : Walk (codeGram (fun j=>T (p j))) i j := by
    have H := path (cD (Fin.cast d3.symm i) (Fin.cast d3.symm j))
    simpa only [cast,Fin.cast_cast,Fin.cast_refl,id] using H
  obtain ⟨cA,dA⟩ := connected_dependency_scaled_gram_transfer (fun i=>v (A i)) (fun i=>T (p i))
    (fun i=>u (p i)) (fun i=>up _) (fun i j=>SY _ _) paths dep
  have pos i : 0<dot (v (A i)) (v (A i)) := by
    apply centroid_heavy_self_positive
    have T := mass _ (HS (mm (p i)))
    rw [hz _ (mm (p i)),AwgnFieldToolkit.zero_add] at T
    exact T
  have non i j (ne : i≠j) : dot (v (A i)) (v (A j))≤0 := by
    change dot (v (idx (p i))) (v (idx (p j)))≤0
    rw [SY]
    have H := mul_nonneg (le_of_lt (mul_pos (up (p i)) (up (p j))))
      (show 0≤ -(dot (T (p i)) (T (p j))) by have P:=nonac _ _ (fun E=>ne (pi i j E));grind only)
    grind only
  obtain ⟨l,lp,lm,lz,aff,ti⟩ := connected_nonacute_dependent_simplex (fun i=>v (A i)) pos non cA dA
  exact ⟨A,B,fun i=>HS (mm _),fun i=>HS (mm _),fun i=>hz _ (mm _),fun i=>hz _ (mm _),si,AB,BI,Boff,l,lp,lm,lz,aff,ti⟩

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
