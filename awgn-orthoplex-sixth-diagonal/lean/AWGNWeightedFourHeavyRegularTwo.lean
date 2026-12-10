import AWGNSixthLabelledPairTwoPolarLower
import AWGNIndexedRankWholeGeometry
import AWGNActualFourHeavyUnitGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm IndexedRank OriginData orthogBlocks countSites VectorBlock)

set_option maxHeartbeats 1500000 in
theorem weighted_four_heavy_two_regular_lower {m n k : Nat}
    {V : Fin m→Fin (n+3)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (X : Nat→Fin m→Fin (n+3)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (hk0 : 0≤K) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+3)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (finite : ∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges
      (fun t=>T t*B.center X t j) (v B j/ω B))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u)
    (HH FF : List (CentroidBlock m)) (Hn : HH.Nodup) (Fn : FF.Nodup)
    (HS : HH⊆centroidBlocks C) (FS : FF⊆centroidBlocks C) 
    (hz : ∀ B∈HH,ω B=0) (fp : ∀ B∈FF,0<ω B)
    (four : HH.length=4) (fnum : FF.length=k)
    (y : Fin 4→Fin 3→R) (u : Fin 4→R) (up : ∀ i,0<u i)
    (gram : ∀ i j,dot (v (HH.get (Fin.cast four.symm i))) (v (HH.get (Fin.cast four.symm j)))=dot (y i) (y j))
    (unit : ∀ i,dot (fun j=>y i j/u i) (fun j=>y i j/u i)=1)
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L0 : List (VectorBlock R 3)} {O0 : OriginData (fun i j=>y i j/u i) L0}
    (C0 : IndexedRank (fun i j=>y i j/u i) O0)
    (OC : O0.flatten.Perm (List.finRange 4)) (OO : L0.Pairwise orthogBlocks)
    (P : VectorBlock R 3) (ps : C0.singularBlocks=[P]) (ps2 : P.count=2)
    (rg2 : countSites C0.regularBlocks=2) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*((((k+1:Nat):R))*(((k+1:Nat):R))-((k+1:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  obtain ⟨p,q,pq,dep,indep,ortho⟩ := indexed_four_extract_regular_two_singular_pair C0 OC OO P ps ps2 rg2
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
  obtain ⟨⟨c,cp,rel⟩,ab,det⟩ := labelled_pair_two_polar_geometry
    (fun i=>v (A i)) (fun i=>v (B i)) a b (fun i=>u (p i)) (fun i=>u (q i))
    (fun i=>up _) (fun i=>up _) (fun i j=>SY _ _) (fun i j=>SY _ _) (fun i=>SY _ _)
    (fun i=>unit _) (fun i=>unit _) (nonac _ _ (fun E=>by have H:=pi _ _ E;omega))
    (nonac _ _ (fun E=>by have H:=qi _ _ E;omega)) dep indep (fun i=>ortho 0 i)
  exact weighted_sixth_labelled_pair_two_polar_lower C hfull reg ho hKept X hX T hT ht K hk0 cap w ω v
    h0 hw hv mass finite φ φ0 φ1 A B FF Fn (fun i=>HS (mm _)) (fun i=>HS (mm _)) FS
    (fun i=>hz _ (mm _)) (fun i=>hz _ (mm _)) fp fnum si c cp rel ab det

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
