import AWGNEighthTriangleRegularActualEnergy
import AWGNEighthWeightedPairTriangle
import AWGNEighthTriangleTwoRegularLabels

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent)

set_option maxHeartbeats 7200000 in
theorem weighted_eighth_labelled_triangle_two_regular_lower {m n k : Nat}
    {V : Fin m→Fin (n+4)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (X : Nat→Fin m→Fin (n+4)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (hk0 : 0≤K) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+4)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (finite : ∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges
      (fun t=>T t*B.center X t j) (v B j/ω B))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u)
    (A : Fin 3→CentroidBlock m) (B : Fin 2→CentroidBlock m) (FF : List (CentroidBlock m)) (Fn : FF.Nodup)
    (am : ∀ i,A i∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C) (FS : FF⊆centroidBlocks C)
    (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0) (fp : ∀ B∈FF,0<ω B)
    (lens : FF.length=k+1) (srcInj : ∀ i j,(Fin.addCases (motive:=fun _=>CentroidBlock m) A B) i=(Fin.addCases (motive:=fun _=>CentroidBlock m) A B) j→i=j)
    (l : Fin 3→R) (lp : ∀ i,0<l i) (lm : finSum l=1)
    (lz : coordinates (fun i=>v (A i)) l=(fun _=>0))
    (aff : ∀ c : Fin 3→R,finSum c=0→coordinates (fun i=>v (A i)) c=(fun _=>0)→∀ i,c i=0)
    (tind : CoordinateIndependent (fun i : Fin 2=>v (A i.succ)))
    (Vind : CoordinateIndependent (fun i=>v (B i)))
    (off : ∀ i j,i≠j→dot (v (B i)) (v (B j))≤0)
    (AB : ∀ i j,dot (v (A i)) (v (B j))=0)
    (fullLen : (centroidBlocks C).length=5+(k+1)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*((((k+2:Nat):R))*(((k+2:Nat):R))-((k+2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  let F := fun i : Fin (k+1)=>FF.get (Fin.cast lens.symm i)
  let f := fun i j=>v (F i) j/ω (F i)
  have fm i : F i∈centroidBlocks C := FS (FF.get_mem _)
  have fpos i : 0<ω (F i) := fp _ (FF.get_mem _)
  have fd i j : F i≠A j := by
    intro X
    have Q:=fpos i
    rw [X,az] at Q
    grind only
  have fb i j : F i≠B j := by
    intro X
    have H:=fpos i
    rw [X,bz j] at H
    grind only
  have bd j i : B i≠A j := by
    intro E
    have J : (Fin.addCases (motive:=fun _=>CentroidBlock m) A B) (Fin.natAdd 3 i)=
        (Fin.addCases (motive:=fun _=>CentroidBlock m) A B) (Fin.castAdd 2 j) := by
      rwa [Fin.addCases_left,Fin.addCases_right]
    have H := congrArg (fun i : Fin 5=>i.val) (srcInj _ _ J)
    change 3+i.val=j.val at H
    have I := j.isLt
    omega
  have fj : Function.Injective F := by
    intro a b E
    have h := nodup_list_get_inj Fn _ _ E
    exact Fin.ext (congrArg (fun q : Fin FF.length=>q.val) h)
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
  let P : Fin (3+2)→CentroidBlock m := Fin.addCases (motive:=fun _=>CentroidBlock m) A B
  have pm i : P i∈centroidBlocks C := by
    refine Fin.addCases (m:=3) (n:=2) (fun i=>?_) (fun j=>?_) i
    · simpa only [P,Fin.addCases_left] using am i
    · simpa only [P,Fin.addCases_right] using bm j
  have pz i : ω (P i)=0 := by
    refine Fin.addCases (m:=3) (n:=2) (fun i=>?_) (fun j=>?_) i
    · simpa only [P,Fin.addCases_left] using az i
    · simpa only [P,Fin.addCases_right] using bz j
  have pn : (List.ofFn P++FF).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨list_ofFn_injective_nodup _ srcInj,Fn,?_⟩
    intro a ha b hb ab
    obtain ⟨i,E⟩ := List.mem_ofFn.mp ha
    have H := fp b hb
    rw [←ab,←E,pz] at H
    grind only
  have sub : List.ofFn P++FF⊆centroidBlocks C := by
    intro d hd
    rcases List.mem_append.mp hd with hd|hd
    · obtain ⟨i,E⟩ := List.mem_ofFn.mp hd
      rw [←E]
      exact pm _
    · exact FS hd
  have leng : (List.ofFn P++FF).length=(centroidBlocks C).length := by
    rw [List.length_append,List.length_ofFn,lens,fullLen]
  have cov D (dm : D∈centroidBlocks C) (na : ∀ i,D≠A i) (nb : ∀ i,D≠B i) : ∃ j,D=F j := by
    rcases List.mem_append.mp (equal_length_nodup_subset_cover _ _ pn sub leng dm) with hd|hd
    · obtain ⟨i,E⟩ := List.mem_ofFn.mp hd
      have bad : ∀ i,P i≠D := by
        refine Fin.addCases (m:=3) (n:=2) (fun i=>?_) (fun j=>?_)
        · simpa only [P,Fin.addCases_left] using Ne.symm (na i)
        · simpa only [P,Fin.addCases_right] using Ne.symm (nb j)
      exact False.elim (bad i E)
    · obtain ⟨i,E⟩ := List.get_of_mem hd
      refine ⟨Fin.cast lens i,?_⟩
      change D=FF.get (Fin.cast lens.symm (Fin.cast lens i))
      simpa only [Fin.cast_cast,Fin.cast_refl,id] using E.symm
  have cover D (dg : D∈centroidBlocks C) (ne : ∀ j,D≠Fin.addCases (motive:=fun _=>CentroidBlock m) A B j) : ∃ j,D=F j :=
    cov D dg (fun i=>by simpa only [Fin.addCases_left] using ne (Fin.castAdd 2 i))
      (fun i=>by simpa only [Fin.addCases_right] using ne (Fin.natAdd 3 i))
  apply eventual_lower_via_subsequence (fun t=>orderedTangentEnergy φ (T t*T t) (X t))
  intro σ ss
  let L := fun (x : Nat→R) (c : R) (h : RealConverges x c)=>limit_along_strict_steps x c h σ ss
  have ts : DivergesPositively (fun t=>T (σ t)) := by
    intro a
    obtain ⟨N,h⟩:=hT a
    exact ⟨N,fun t ht=>h (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
  obtain ⟨τ,_,energy⟩ := eighth_actual_triangle_regular_energy_subsequence C hfull reg ho (fun t=>X (σ t)) (fun i j=>L _ _ (hX i j))
    (fun t=>T (σ t)) A B F bd fd fb (fun {_ _} e=>srcInj _ _ e) am bm fm rank K hk0 (fun t=>ht _) ts (fun t=>cap _)
    (fun t=>w (σ t)) ω v f (fun t=>h0 _) (fun i h=>L _ _ (hw i h)) (fun i h j=>L _ _ (lim i h j)) mass
    az bz fpos l lp lm lz aff tind Vind off AB cover fj (fun i j=>L _ _ (finite _ (fm i) (fpos i) j)) φ φ0 φ1
  exact ⟨τ,energy⟩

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
