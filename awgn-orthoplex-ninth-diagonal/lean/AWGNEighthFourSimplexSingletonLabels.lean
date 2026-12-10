import AWGNIndexedSimplexSingletonLabels
import AWGNActualFourHeavyTriangleSingletonLabels
import AWGNIndexedTriangleSingletonLabelsGeneral
import AWGNIndexedTriangleSingletonLabels

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm IndexedRank OriginData orthogBlocks VectorBlock CoordinateIndependent codeGram Walk ConnectedUnitBlock coordinates finSum countSites)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt div_mul_cancel)

theorem eighth_heavy_four_simplex_singleton_labels {m d : Nat}
    (base : List (CentroidBlock m)) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (HH : List (CentroidBlock m)) (Hn : HH.Nodup) (HS : HH⊆base)
    (hz : ∀ B∈HH,ω B=0) (mass : ∀ D∈base,ω D+coordSize (v D)=1)
    (y : Fin HH.length→Fin 4→R) (u : Fin HH.length→R) (up : ∀ i,0<u i)
    (gram : ∀ i j,dot (v (HH.get i)) (v (HH.get j))=dot (y i) (y j))
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L0 : List (VectorBlock R 4)} {O0 : OriginData (fun i j=>y i j/u i) L0}
    (C0 : IndexedRank (fun i j=>y i j/u i) O0)
    (OC : O0.flatten.Perm (List.finRange HH.length)) (conn : ∀ D∈L0,ConnectedUnitBlock D) (OO : L0.Pairwise orthogBlocks)
    (D : VectorBlock R 4) (DA : C0.singularBlocks=[D]) (d3 : D.count=4)
    (b1 : countSites C0.regularBlocks=1) :
    ∃ (A : Fin 4→CentroidBlock m) (B : CentroidBlock m),
      (∀ i,A i∈base) ∧ B∈base ∧ (∀ i,ω (A i)=0) ∧ ω B=0 ∧
      (∀ i j,Fin.addCases (motive:=fun _=>CentroidBlock m) A (fun _ : Fin 1=>B) i=Fin.addCases (motive:=fun _=>CentroidBlock m) A (fun _ : Fin 1=>B) j→i=j) ∧
      (∀ i,dot (v (A i)) (v B)=0) ∧
      ∃ l : Fin 4→R, (∀ i,0<l i) ∧ finSum l=1 ∧ coordinates (fun i=>v (A i)) l=(fun _=>0) ∧
        (∀ c : Fin 4→R,finSum c=0→coordinates (fun i=>v (A i)) c=(fun _=>0)→∀ i,c i=0) ∧
        CoordinateIndependent (fun i : Fin 3=>v (A i.succ)) := by
  obtain ⟨p,q,pq,dep,pg,orth⟩ := indexed_extract_regular_singleton_singular_simplex C0 OC OO D DA d3 b1
  let idx := fun i : Fin HH.length=>HH.get i
  let src : Fin (4+1)→Fin HH.length := Fin.addCases p q
  let A := fun i=>idx (p i)
  let B := idx (q 0)
  let T := fun i j=>y i j/u i
  have pi i j (E : p i=p j) : i=j := by
    have E' : src (Fin.castAdd 1 i)=src (Fin.castAdd 1 j) := by simpa only [src,Fin.addCases_left] using E
    exact Fin.ext (congrArg (fun k : Fin 5=>k.val) (pq _ _ E'))
  have S i : Fin.addCases (motive:=fun _=>CentroidBlock m) A (fun _ : Fin 1=>B) i=idx (src i) := by
    refine Fin.addCases (m:=4) (n:=1) ?_ ?_ i
    · intro i;simp only [src,A,Fin.addCases_left]
    · intro j
      have H : j=0 := Subsingleton.elim _ _
      subst j
      simp only [src,B,Fin.addCases_right]
  have si i j (E : Fin.addCases (motive:=fun _=>CentroidBlock m) A (fun _ : Fin 1=>B) i=Fin.addCases (motive:=fun _=>CentroidBlock m) A (fun _ : Fin 1=>B) j) : i=j := by
    rw [S,S] at E
    have H := nodup_list_get_inj Hn _ _ E
    exact pq _ _ (Fin.ext (congrArg (fun k : Fin HH.length=>k.val) H))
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
  have AB i : dot (v (A i)) (v B)=0 := by
    change dot (v (idx (p i))) (v (idx (q 0)))=0
    rw [SY,orth i 0,AwgnFieldToolkit.mul_zero]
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
        exact ne (Fin.ext (congrArg (fun j : Fin 4=>j.val) E))
      · have E i : T (p (cast i))=D.vector i := by
          have H := pg (cast i)
          simpa only [cast,Fin.cast_cast,Fin.cast_refl,id] using H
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
  exact ⟨A,B,fun i=>HS (mm _),HS (mm _),fun i=>hz _ (mm _),hz _ (mm _),si,AB,l,lp,lm,lz,aff,ti⟩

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
