import AWGNEighthTriangleSingletonLabelsGeneral
import AWGNIndexedTwoSingularBlocksSizes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm IndexedRank OriginData orthogBlocks VectorBlock CoordinateIndependent codeGram Walk ConnectedUnitBlock coordinates finSum countSites)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt div_mul_cancel)

def CentroidSimplexData {r m d : Nat} (base : List (CentroidBlock m))
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R) (A : Fin (r+1)→CentroidBlock m) : Prop :=
    (∀ i,A i∈base) ∧ (∀ i,ω (A i)=0) ∧
    ∃ l : Fin (r+1)→R, (∀ i,0<l i) ∧ finSum l=1 ∧ coordinates (fun i=>v (A i)) l=(fun _=>0) ∧
      (∀ c : Fin (r+1)→R,finSum c=0→coordinates (fun i=>v (A i)) c=(fun _=>0)→∀ i,c i=0) ∧
      CoordinateIndependent (fun i : Fin r=>v (A i.succ))

theorem eighth_heavy_two_simplex_labels {m d a b : Nat}
    (base : List (CentroidBlock m)) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (HH : List (CentroidBlock m)) (Hn : HH.Nodup) (HS : HH⊆base)
    (hz : ∀ B∈HH,ω B=0) (mass : ∀ D∈base,ω D+coordSize (v D)=1)
    (y : Fin HH.length→Fin 4→R) (u : Fin HH.length→R) (up : ∀ i,0<u i)
    (gram : ∀ i j,dot (v (HH.get i)) (v (HH.get j))=dot (y i) (y j))
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L0 : List (VectorBlock R 4)} {O0 : OriginData (fun i j=>y i j/u i) L0}
    (C0 : IndexedRank (fun i j=>y i j/u i) O0)
    (OC : O0.flatten.Perm (List.finRange HH.length)) (conn : ∀ D∈L0,ConnectedUnitBlock D) (OO : L0.Pairwise orthogBlocks)
    (D E : VectorBlock R 4) (DE : C0.singularBlocks=[D,E]) (reg : C0.regularBlocks=[])
    (da : D.count=a+1) (eb : E.count=b+1) :
    ∃ (A : Fin (a+1)→CentroidBlock m) (B : Fin (b+1)→CentroidBlock m),
      (∀ i j,Fin.addCases (motive:=fun _=>CentroidBlock m) A B i=
        Fin.addCases (motive:=fun _=>CentroidBlock m) A B j→i=j) ∧
      (∀ i j,dot (v (A i)) (v (B j))=0) ∧
      CentroidSimplexData base ω v A ∧ CentroidSimplexData base ω v B := by
  obtain ⟨p,q,pq,depA,depB,pE,qE,orth⟩ :=
    indexed_extract_two_singular_blocks_sizes C0 OC OO D E DE reg da eb
  let idx := fun i : Fin HH.length=>HH.get i
  let A := fun i=>idx (p i)
  let B := fun i=>idx (q i)
  let T := fun i j=>y i j/u i
  have pi i j (e : p i=p j) : i=j := by
    apply Fin.ext
    exact congrArg (fun x : Fin ((a+1)+(b+1))=>x.val) (pq (Fin.castAdd (b+1) i) (Fin.castAdd (b+1) j)
      (by simpa only [Fin.addCases_left] using e))
  have qi i j (e : q i=q j) : i=j := by
    apply Fin.ext
    have ep := congrArg Fin.val (pq (Fin.natAdd (a+1) i) (Fin.natAdd (a+1) j)
      (by simpa only [Fin.addCases_right] using e))
    exact Nat.add_left_cancel ep
  have S i : Fin.addCases (motive:=fun _=>CentroidBlock m) A B i=idx (Fin.addCases p q i) := by
    refine Fin.addCases (m:=a+1) (n:=b+1) ?_ ?_ i
    · intro i;simp only [A,Fin.addCases_left]
    · intro j;simp only [B,Fin.addCases_right]
  have si i j (e : Fin.addCases (motive:=fun _=>CentroidBlock m) A B i=
       Fin.addCases (motive:=fun _=>CentroidBlock m) A B j) : i=j := by
    rw [S,S] at e
    exact pq _ _ (nodup_list_get_inj Hn _ _ e)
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
  have make {r : Nat} (F : VectorBlock R 4) (fs : F∈C0.singularBlocks)
      (fr : F.count=r+1) (p : Fin (r+1)→Fin HH.length)
      (pi : ∀ i j,p i=p j→i=j)
      (pg : ∀ i,F.vector (Fin.cast fr.symm i)=T (p i))
      (dep : ¬CoordinateIndependent (fun i=>T (p i))) :
      CentroidSimplexData base ω v (fun i=>idx (p i)) := by
    have fm : F∈L0 := by
      apply C0.whole_reorder.symm.subset
      rw [List.mem_append]
      exact Or.inr fs
    have cF := (conn F fm).conn
    let cast := fun i : Fin F.count=>Fin.cast fr i
    have path {i j : Fin F.count} (W : Walk (codeGram F.vector) i j) :
        Walk (codeGram (fun j=>T (p j))) (cast i) (cast j) := by
      induction W with
      | zero => exact Walk.zero
      | @step b c w ne lt ih =>
        apply Walk.step ih
        · intro E
          exact ne (Fin.ext (congrArg (fun j : Fin (r+1)=>j.val) E))
        · have EE i : T (p (cast i))=F.vector i := by
            have Q := (pg (cast i)).symm
            simpa only [cast,Fin.cast_cast,Fin.cast_refl,id] using Q
          change dot (T (p (cast b))) (T (p (cast c)))<0
          rw [EE,EE]
          exact lt
    have paths i j : Walk (codeGram (fun j=>T (p j))) i j := by
      have H := path (cF (Fin.cast fr.symm i) (Fin.cast fr.symm j))
      simpa only [cast,Fin.cast_cast,Fin.cast_refl,id] using H
    obtain ⟨cA,dA⟩ := connected_dependency_scaled_gram_transfer
      (fun i=>v (idx (p i))) (fun i=>T (p i))
      (fun i=>u (p i)) (fun i=>up _) (fun i j=>SY _ _) paths dep
    have pos i : 0<dot (v (idx (p i))) (v (idx (p i))) := by
      apply centroid_heavy_self_positive
      have T := mass _ (HS (mm (p i)))
      rw [hz _ (mm (p i)),AwgnFieldToolkit.zero_add] at T
      exact T
    have non i j (ne : i≠j) : dot (v (idx (p i))) (v (idx (p j)))≤0 := by
      rw [SY]
      have H := mul_nonneg (le_of_lt (mul_pos (up (p i)) (up (p j))))
        (show 0≤ -(dot (T (p i)) (T (p j))) by have P:=nonac _ _ (fun E=>ne (pi i j E));grind only)
      grind only
    exact ⟨fun i=>HS (mm _),fun i=>hz _ (mm _),
      connected_nonacute_dependent_simplex (fun i=>v (idx (p i))) pos non cA dA⟩
  exact ⟨A,B,si,AB,make D (by rw [DE];simp) da p pi pE depA,
    make E (by rw [DE];simp) eb q qi qE depB⟩

theorem addCases_swap_injective {a b : Nat} {X : Type}
    (A : Fin a→X) (B : Fin b→X)
    (inj : ∀ i j,Fin.addCases (motive:=fun _=>X) A B i=
      Fin.addCases (motive:=fun _=>X) A B j→i=j) :
    ∀ i j,Fin.addCases (motive:=fun _=>X) B A i=Fin.addCases (motive:=fun _=>X) B A j→i=j := by
  intro i j
  refine Fin.addCases (m:=b) (n:=a) (fun i=>?_) (fun i=>?_) i <;>
    refine Fin.addCases (m:=b) (n:=a) (fun j=>?_) (fun j=>?_) j <;>
    simp only [Fin.addCases_left,Fin.addCases_right]
  · intro H
    have hi := inj (Fin.natAdd a i) (Fin.natAdd a j) (by simpa only [Fin.addCases_right] using H)
    apply Fin.ext
    have G := congrArg (fun k : Fin (a+b)=>k.val) hi
    change a+i.val=a+j.val at G
    exact Nat.add_left_cancel G
  · intro H
    have hi := inj (Fin.natAdd a i) (Fin.castAdd b j) (by simpa only [Fin.addCases_left,Fin.addCases_right] using H)
    have G := congrArg (fun k : Fin (a+b)=>k.val) hi
    change a+i.val=j.val at G
    have x:=j.isLt
    omega
  · intro H
    have hi := inj (Fin.castAdd b i) (Fin.natAdd a j) (by simpa only [Fin.addCases_left,Fin.addCases_right] using H)
    have G := congrArg (fun k : Fin (a+b)=>k.val) hi
    change i.val=a+j.val at G
    have x:=i.isLt
    omega
  · intro H
    have hi := inj (Fin.castAdd b i) (Fin.castAdd b j) (by simpa only [Fin.addCases_left] using H)
    have E : i=j := Fin.ext (congrArg (fun k : Fin (a+b)=>k.val) hi)
    exact congrArg (Fin.natAdd b) E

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
