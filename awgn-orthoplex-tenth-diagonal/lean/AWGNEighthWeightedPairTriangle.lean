import AWGNEighthActualPairTriangle
import AWGNEighthTwoSimplexLabels
import AWGNSimplexSingletonLabelCoverage
import AWGNActualFourHeavyTwoPairLabels

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm IndexedRank OriginData orthogBlocks countSites coordinates finSum gathered Walk codeGram)

set_option maxHeartbeats 1500000 in
theorem eighth_weighted_labelled_pair_triangle_lower {m n k : Nat}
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
    (A : Fin 2→CentroidBlock m) (B : Fin 3→CentroidBlock m) (FF : List (CentroidBlock m)) (Fn : FF.Nodup)
    (am : ∀ i,A i∈centroidBlocks C) (bm : ∀ i,B i∈centroidBlocks C) (FS : FF⊆centroidBlocks C)
    (az : ∀ i,ω (A i)=0) (bz : ∀ i,ω (B i)=0) (fp : ∀ B∈FF,0<ω B)
    (lens : FF.length=k) (srcInj : ∀ i j,(Fin.addCases (motive:=fun _=>CentroidBlock m) A B) i=(Fin.addCases (motive:=fun _=>CentroidBlock m) A B) j→i=j)
    (l : Fin 2→R) (lp : ∀ i,0<l i) (lm : finSum l=1)
    (lz : coordinates (fun i=>v (A i)) l=(fun _=>0))
    (aff : ∀ c : Fin 2→R,finSum c=0→coordinates (fun i=>v (A i)) c=(fun _=>0)→∀ i,c i=0)
    (tind : AwgnFieldProjection.CoordinateIndependent (fun i : Fin 1=>v (A i.succ)))
    (lB : Fin 3→R) (lpB : ∀ i,0<lB i) (lmB : finSum lB=1)
    (lzB : coordinates (fun i=>v (B i)) lB=(fun _=>0))
    (affB : ∀ c : Fin 3→R,finSum c=0→coordinates (fun i=>v (B i)) c=(fun _=>0)→∀ i,c i=0)
    (tindB : AwgnFieldProjection.CoordinateIndependent (fun i : Fin 2=>v (B i.succ)))
    (AB : ∀ i j,dot (v (A i)) (v (B j))=0)
    (fullLen : (centroidBlocks C).length=5+k) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*((((k+1:Nat):R))*(((k+1:Nat):R))-((k+1:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  let F := fun i : Fin k=>FF.get (Fin.cast lens.symm i)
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
    have J : (Fin.addCases (motive:=fun _=>CentroidBlock m) A B) (Fin.natAdd 2 i)=
        (Fin.addCases (motive:=fun _=>CentroidBlock m) A B) (Fin.castAdd 3 j) := by
      rwa [Fin.addCases_left,Fin.addCases_right]
    have H := congrArg (fun i : Fin 5=>i.val) (srcInj _ _ J)
    change 2+i.val=j.val at H
    have I := j.isLt
    omega
  have fj a b (E : F a=F b) : a=b := by
    have h := nodup_list_get_inj Fn _ _ E
    exact Fin.ext (congrArg (fun q : Fin FF.length=>q.val) h)
  let ret : CentroidBlock m→Fin (k+1) :=
    fun D=>if h : ∃ r,F r=D then (Classical.choose h).succ else 0
  have ra a : ret (A a)=0 := by
    have nf : ¬∃ r,F r=A a := by rintro ⟨r,E⟩;exact fd r a E
    simp only [ret,dite_eq_right nf]
  have rb j : ret (B j)=0 := by
    have nf : ¬∃ r,F r=B j := by rintro ⟨r,E⟩;exact fb r j E
    simp only [ret,dite_eq_right nf]
  have rf r : ret (F r)=r.succ := by
    have yes : ∃ a,F a=F r := ⟨r,rfl⟩
    simp only [ret,dite_eq_left yes,Fin.succ_inj]
    exact fj _ _ (Classical.choose_spec yes)
  let retAB : CentroidBlock m→Fin (k+2) := fun D=>
    if h : ∃ r,F r=D then (Classical.choose h).succ.succ
    else if ∃ i,B i=D then (0:Fin (k+1)).succ else 0
  have raAB j : retAB (A j)=0 := by
    have noF : ¬∃ r,F r=A j := by rintro ⟨r,E⟩;exact fd r j E
    have noB : ¬∃ r,B r=A j := by rintro ⟨r,E⟩;exact bd j r E
    simp only [retAB,dite_eq_right noF,ite_eq_right noB]
  have rbAB j : retAB (B j)=(0:Fin (k+1)).succ := by
    have noF : ¬∃ r,F r=B j := by rintro ⟨r,E⟩;exact fb r j E
    have yes : ∃ r,B r=B j := ⟨j,rfl⟩
    simp only [retAB,dite_eq_right noF,ite_eq_left yes]
  have rfAB i : retAB (F i)=i.succ.succ := by
    have yes : ∃ a,F a=F i := ⟨i,rfl⟩
    simp only [retAB,dite_eq_left yes,Fin.succ_inj]
    exact fj _ _ (Classical.choose_spec yes)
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
  let P : Fin (2+3)→CentroidBlock m := Fin.addCases (motive:=fun _=>CentroidBlock m) A B
  have pm i : P i∈centroidBlocks C := by
    refine Fin.addCases (m:=2) (n:=3) (fun i=>?_) (fun j=>?_) i
    · simpa only [P,Fin.addCases_left] using am i
    · simpa only [P,Fin.addCases_right] using bm j
  have pz i : ω (P i)=0 := by
    refine Fin.addCases (m:=2) (n:=3) (fun i=>?_) (fun j=>?_) i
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
        refine Fin.addCases (m:=2) (n:=3) (fun i=>?_) (fun j=>?_)
        · simpa only [P,Fin.addCases_left] using Ne.symm (na i)
        · simpa only [P,Fin.addCases_right] using Ne.symm (nb j)
      exact False.elim (bad i E)
    · obtain ⟨i,E⟩ := List.get_of_mem hd
      refine ⟨Fin.cast lens i,?_⟩
      change D=FF.get (Fin.cast lens.symm (Fin.cast lens i))
      simpa only [Fin.cast_cast,Fin.cast_refl,id] using E.symm
  exact eighth_actual_pair_triangle_lower C hfull reg ho X hX T A B F bd fd fb am bm fm ret ra retAB raAB rbAB rfAB rb rf
    rank K hk0 ht hT cap w ω v f h0 hw lim mass az bz fpos l lp lm lz aff tind lB lpB lmB lzB affB tindB AB cov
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
