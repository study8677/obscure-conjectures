import AWGNIndexedTwoSingularPairs
import AWGNLabelledTwoRayOppositeGeometry
import AWGNActualFourHeavyUnitGeometry
import AWGNFourInteriorDeficitRates

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot IndexedRank OriginData orthogBlocks VectorBlock)

set_option maxHeartbeats 1700000 in
theorem actual_four_heavy_two_pair_labels {m d : Nat}
    (base : List (CentroidBlock m)) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (HH : List (CentroidBlock m)) (Hn : HH.Nodup)
    (HS : HH⊆base) 
    (hz : ∀ B∈HH,ω B=0)
    (four : HH.length=4)
    (y : Fin 4→Fin 3→R) (u : Fin 4→R) (up : ∀ i,0<u i)
    (gram : ∀ i j,dot (v (HH.get (Fin.cast four.symm i))) (v (HH.get (Fin.cast four.symm j)))=dot (y i) (y j))
    (unit : ∀ i,dot (fun j=>y i j/u i) (fun j=>y i j/u i)=1)
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L0 : List (VectorBlock R 3)} {O0 : OriginData (fun i j=>y i j/u i) L0}
    (C0 : IndexedRank (fun i j=>y i j/u i) O0)
    (OC : O0.flatten.Perm (List.finRange 4)) (OO : L0.Pairwise orthogBlocks)
    (sn : C0.singularCount=2) (sr : C0.regularBlocks=[])
    (sz : ∀ b∈C0.singularBlocks,b.count=2) :
    ∃ A B : Fin 2→CentroidBlock m,
      (∀ i,A i∈base) ∧ (∀ i,B i∈base) ∧
      (∀ i,ω (A i)=0) ∧ (∀ i,ω (B i)=0) ∧ (∀ i j,fourSource A B i=fourSource A B j→i=j) ∧
      (dot (v (A 0)) (v (B 0))=0) ∧
      dot (v (A 1)) (v (A 0))<0 ∧ dot (v (B 1)) (v (B 0))<0 ∧
      ∃ cA cB : R,0<cA ∧ 0<cB ∧ (∀ j,v (A 1) j= -(cA*v (A 0) j)) ∧
      (∀ j,v (B 1) j= -(cB*v (B 0) j)) := by
  obtain ⟨p,q,pq,dep,indep,ortho⟩ := indexed_four_extract_two_singular_pairs C0 OC OO sn sr sz
  let idx := fun i : Fin 4=>HH.get (Fin.cast four.symm i)
  let src := Fin.addCases (motive:=fun _=>Fin 4) (m:=2) (n:=2) p q
  let A := fun i=>idx (p i)
  let B := fun i=>idx (q i)
  let Y := fun i j=>y i j/u i
  let a := fun i=>Y (p i)
  let b := fun i=>Y (q i)
  have pi i j (E : p i=p j) : i=j := by
    have E' : src (Fin.castAdd 2 i)=src (Fin.castAdd 2 j) := by simpa only [src,Fin.addCases_left] using E
    exact Fin.ext (congrArg (fun k : Fin 4=>k.val) (pq _ _ E'))
  have qi i j (E : q i=q j) : i=j := by
    have E' : src (Fin.natAdd 2 i)=src (Fin.natAdd 2 j) := by simpa only [src,Fin.addCases_right] using E
    have J := congrArg (fun k : Fin 4=>k.val) (pq _ _ E')
    change 2+i.val=2+j.val at J
    exact Fin.ext (by omega)
  have hsrc i : fourSource A B i=idx (src i) := by
    refine Fin.addCases (m:=2) (n:=2) (fun i=>?_) (fun i=>?_) i
    · rw [fourSource_left];dsimp [src];rw [Fin.addCases_left]
    · rw [fourSource_right];dsimp [src];rw [Fin.addCases_right]
  have si i j (E : fourSource A B i=fourSource A B j) : i=j := by
    rw [hsrc,hsrc] at E
    have H := nodup_list_get_inj Hn _ _ E
    exact pq _ _ (Fin.ext (congrArg (fun k : Fin HH.length=>k.val) H))
  have mm i : idx i∈HH := HH.get_mem _
  have sc i : (fun j=>u i*Y i j)=y i := by
    funext j
    have J := AwgnFieldToolkit.div_mul_cancel (a:=y i j) (show u i≠0 by have P:=up i;grind only)
    dsimp [Y]
    grind only
  have SY i j : dot (v (idx i)) (v (idx j))=(u i*u j)*dot (Y i) (Y j) := by
    change dot (v (idx i)) (v (idx j))=(u i*u j)*dot (Y i) (Y j)
    rw [gram,←sc i,←sc j,dot_scale_left_real,dot_scale_right_real]
    grind only
  obtain ⟨na,cA,ca,rA⟩ := labelled_two_ray_opposite_geometry (fun i=>v (A i)) a (fun i=>u (p i))
    (fun i=>up _) (fun i j=>SY _ _) (fun i=>unit _) (nonac _ _ (fun E=>by have H:=pi _ _ E;omega)) dep
  obtain ⟨nb,cB,cb,rB⟩ := labelled_two_ray_opposite_geometry (fun i=>v (B i)) b (fun i=>u (q i))
    (fun i=>up _) (fun i j=>SY _ _) (fun i=>unit _) (nonac _ _ (fun E=>by have H:=qi _ _ E;omega)) indep
  have AB : dot (v (A 0)) (v (B 0))=0 := by
    change dot (v (idx (p 0))) (v (idx (q 0)))=0
    rw [SY,ortho 0 0,AwgnFieldToolkit.mul_zero]
  exact ⟨A,B,fun i=>HS (mm _),fun i=>HS (mm _),fun i=>hz _ (mm _),fun i=>hz _ (mm _),si,
    AB,na,nb,cA,cB,ca,cb,rA,rB⟩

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
