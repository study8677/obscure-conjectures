import AWGNActualSpanningHeavyGroups
import AWGNActualSpanningComponentLabels

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent VectorBlock)

theorem disjoint_dependent_group_retraction {m q k : Nat} (a : Fin q→Nat) (qp : 0<q)
    (A : (i : Fin q)→Fin (a i+1)→CentroidBlock m) (F : Fin k→CentroidBlock m)
    (dis : ∀ i j,i≠j→∀ u v,A i u≠A j v)
    (fd : ∀ i j k,A i j≠F k) (fi : ∀ i j,F i=F j→i=j) :
    ∃ r : CentroidBlock m→Fin (q+k), (∀ i j,r (A i j)=Fin.castAdd k i) ∧
      ∀ i,r (F i)=Fin.natAdd q i := by
  classical
  let r : CentroidBlock m→Fin (q+k) := fun D=>
    if h : ∃ j,F j=D then Fin.natAdd q (Classical.choose h)
    else if h : ∃ j : Sigma (fun i : Fin q=>Fin (a i+1)),A j.1 j.2=D then
      Fin.castAdd k (Classical.choose h).1
    else ⟨0,by omega⟩
  refine ⟨r,?_,?_⟩
  · intro i j
    have N : ¬∃ k,F k=A i j := fun ⟨k,E⟩=>fd i j k E.symm
    have H : ∃ k : Sigma (fun i : Fin q=>Fin (a i+1)),A k.1 k.2=A i j := ⟨⟨i,j⟩,rfl⟩
    have C : (Classical.choose H).1=i := Classical.byContradiction (fun ne=>
      dis _ _ ne _ _ (Classical.choose_spec H))
    simp only [r,dite_eq_right N,dite_eq_left H,C]
  · intro i
    have H : ∃ j,F j=F i := ⟨i,rfl⟩
    have E := fi _ _ (Classical.choose_spec H)
    simp only [r,dite_eq_left H,E]

set_option maxHeartbeats 2600000 in
theorem weighted_spanning_singular_family_lower {m n h f : Nat}
    {V : Fin m→Fin (n+3)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (X : Nat→Fin m→Fin (n+3)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (hk0 : 0≤K) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+3)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (finite : ∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges (fun t=>T t*B.center X t j) (v B j/ω B))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u)
    (HH FF : List (CentroidBlock m)) (Hn : HH.Nodup) (Fn : FF.Nodup)
    (HS : HH⊆centroidBlocks C) (FS : FF⊆centroidBlocks C)
    (hz : ∀ i∈HH,ω i=0) (fp : ∀ i∈FF,0<ω i) (len : HH.length=h) (fl : FF.length=f)
    (y : Fin h→Fin 3→R) (u : Fin h→R) (up : ∀ i,0<u i)
    (g : ∀ i j,dot (v (HH.get (Fin.cast len.symm i))) (v (HH.get (Fin.cast len.symm j)))=dot (y i) (y j))
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L₀ : List (VectorBlock R 3)} {O₀ : OriginData (fun i j=>y i j/u i) L₀} (C₀ : IndexedRank (fun i j=>y i j/u i) O₀)
    (OC : O₀.flatten.Perm (List.finRange h))
    (conn : ∀ D∈L₀,AwgnFieldProjection.ConnectedUnitBlock D) (OO : L₀.Pairwise orthogBlocks)
    (r0 : C₀.regularBlocks=[]) (rk : C₀.singularBlocks.length+3=h) (five : 5≤h) :
    let k := C₀.singularBlocks.length+f
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  intro k
  let S := C₀.singularBlocks
  let a := fun i : Fin S.length=>(S.get i).count-1
  obtain ⟨A,am,az,dis,l,lp,lm,lz,aff,pick,ei⟩ :=
    actual_spanning_singular_family_labels (centroidBlocks C) HH Hn HS len ω v hz mass y u up g nonac
      C₀ OC conn OO r0 rk
  let F := fun i : Fin f=>FF.get (Fin.cast fl.symm i)
  let vf := fun i j=>v (F i) j/ω (F i)
  have fm i : F i∈centroidBlocks C := FS (FF.get_mem _)
  have fpos i : 0<ω (F i) := fp _ (FF.get_mem _)
  have fd i j k : A i j≠F k := by
    intro E
    have H := az i j
    rw [E] at H
    have p:=fpos k
    grind only
  have fj a b (E : F a=F b) : a=b := by
    have h := nodup_list_get_inj Fn _ _ E
    exact Fin.ext (congrArg (fun q : Fin FF.length=>q.val) h)
  have qp : 0<S.length := by dsimp [S];omega
  obtain ⟨ret,ra,rf⟩ := disjoint_dependent_group_retraction a qp A F dis fd fj
  have rank : countSites C.singularTails=n := by
    have z : countSites C.regularBlocks=0 := by simp [reg,countSites]
    have p := C.split_cardinalities.1
    have q := C.kept_summary.1
    omega
  have lim (D : CentroidBlock m) (dm : D∈centroidBlocks C) t :
      RealConverges (fun s=>w s D*centroidCodeScaled X T s D t) (v D t) := by
    have H := hv D dm t
    unfold centroidCodeScaled
    have E : (fun s=>w s D*(T s*D.center X s t))=(fun s=>w s D*T s*D.center X s t) := by funext s;grind only
    rwa [E]
  exact actual_spanning_heavy_groups_lower a C full reg ho X hX T A F am fm dis fd ret ra rf rank
    K hk0 ht hT cap w ω v vf h0 hw lim mass az fpos l lp lm lz aff pick ei
    (fun i=>finite _ (fm i) (fpos i)) φ φ0 φ1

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
