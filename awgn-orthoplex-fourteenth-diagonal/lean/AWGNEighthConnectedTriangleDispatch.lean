import AWGNTriangleActualFour
import AWGNDependentPairRelation

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot IndexedRank OriginData orthogBlocks countSites coordinates finSum gathered Walk codeGram)

set_option maxHeartbeats 1500000 in
theorem weighted_eighth_connected_triangle_dispatch {m n k : Nat}
    {V : Fin m→Fin (n+4)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (hRank : C.singularCount=k+4)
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
    (HH FF : List (CentroidBlock m)) (Hn : HH.Nodup) (Fn : FF.Nodup)
    (HS : HH⊆centroidBlocks C) (FS : FF⊆centroidBlocks C)
    (hz : ∀ B∈HH,ω B=0) (fp : ∀ B∈FF,0<ω B)
    (lens : HH.length+FF.length=k+4) (three : HH.length=3)
    (conn : HeavyConnected v HH)
    (dep : ¬AwgnFieldProjection.CoordinateIndependent (fun i : Fin HH.length=>v (HH.get i))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  let A : Fin 3→CentroidBlock m := fun i=>HH.get (Fin.cast three.symm i)
  let va := fun i=>v (A i)
  have az i : A i∈HH := HH.get_mem _
  have am i : A i∈centroidBlocks C := HS (az i)
  have ai (i j : Fin 3) (h : A i=A j) : i=j := by
    have e := nodup_list_get_inj Hn _ _ h
    exact Fin.ext (congrArg (fun i : Fin HH.length=>i.val) e)
  have a0 i : ω (A i)=0 := hz _ (az i)
  have mA i : coordSize (va i)=1 := by
    have h := mass _ (am i)
    rwa [a0,AwgnFieldToolkit.zero_add] at h
  have depA : ¬AwgnFieldProjection.CoordinateIndependent va := by
    intro H
    apply dep
    exact independent_rows_cast three _ H
  have px := all_singular_mixed_centroid_cross_nonpositive C hfull reg ho X hX T K cap w ω v h0 hw hv
  have vc (i j : Fin 3) : Walk (codeGram va) i j := by
    let f := fun t : Fin HH.length=>Fin.cast three t
    have map t q (h : Walk (codeGram (fun i : Fin HH.length=>v (HH.get i))) t q) :
        Walk (codeGram va) (f t) (f q) := by
      induction h with
      | zero => exact Walk.zero
      | @step u r h0 ne edge ih =>
        apply Walk.step ih
        · intro e
          exact ne (Fin.ext (congrArg (fun x : Fin 3=>x.val) e))
        · change dot (va (f u)) (va (f r))<0
          have eq (s : Fin HH.length) : Fin.cast three.symm (f s)=s := Fin.ext rfl
          simpa only [va,A,eq,codeGram] using edge
    exact map (Fin.cast three.symm i) (Fin.cast three.symm j) (conn _ _)
  obtain ⟨lam,lp,lm,ld,aff,ti⟩ := connected_nonacute_dependent_simplex va
    (fun i=>centroid_heavy_self_positive _ (mA i))
    (fun i j ij=>px _ (am i) _ (am j) (fun e=>ij (ai i j e)) (a0 i)) vc depA
  have Flen : FF.length=k+1 := by omega
  let F := fun i : Fin (k+1)=>FF.get (Fin.cast Flen.symm i)
  have ff i : F i∈FF := FF.get_mem _
  have fm i : F i∈centroidBlocks C := FS (ff i)
  have fpos i : 0<ω (F i) := fp _ (ff i)
  have dis i j : A i≠F j := by
    intro E
    have H := a0 i
    rw [E] at H
    have P := fpos j
    grind only
  have HFn : (HH++FF).Nodup := by
    apply List.pairwise_append.mpr
    exact ⟨Hn,Fn,fun a ha b hb e=>by
      have Q := hz a ha
      have P := fp b hb
      rw [e] at Q
      grind only⟩
  have HFsub : HH++FF⊆centroidBlocks C := by
    intro Z h
    rcases List.mem_append.mp h with h|h
    · exact HS h
    · exact FS h
  have HFlen : (HH++FF).length=(centroidBlocks C).length := by
    rw [List.length_append,centroid_blocks_count,hRank,lens]
  have cov D (dm : D∈centroidBlocks C) (da : ∀ a,D≠A a) : ∃ r,F r=D := by
    have H := equal_length_nodup_subset_cover _ _ HFn HFsub HFlen dm
    rcases List.mem_append.mp H with h|h
    · obtain ⟨t,ht⟩ := List.get_of_mem h
      have e : A (Fin.cast three t)=D := ht
      exact False.elim (da _ e.symm)
    · obtain ⟨t,ht⟩ := List.get_of_mem h
      exact ⟨Fin.cast Flen t,ht⟩
  have fj a b (E : F a=F b) : a=b := by
    have h := nodup_list_get_inj Fn _ _ E
    exact Fin.ext (congrArg (fun q : Fin FF.length=>q.val) h)
  let ret := fun D=>if h : ∃ r,F r=D then (Classical.choose h).succ else 0
  have ra a : ret (A a)=0 := by
    have nf : ¬∃ r,F r=A a := by rintro ⟨r,h⟩;exact dis a r h.symm
    simp only [ret,dite_eq_right nf]
  have rf r : ret (F r)=r.succ := by
    have yes : ∃ a,F a=F r := ⟨r,rfl⟩
    simp only [ret,dite_eq_left yes,Fin.succ_inj]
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
  intro ε he
  have low := all_singular_connected_triangle_codim_four_lower C hfull reg ho X hX T A F dis am fm ret ra rf cov rank
    _ hk0 ht hT cap (fun t i=>w t (A i)) (fun t i=>h0 t (A i))
    (fun i=>by have h := hw (A i) (am i);rwa [a0] at h)
    va (fun i j=>v (F i) j/ω (F i)) mA lam lp lm ld aff ti
    (fun i=>lim (A i) (am i)) (fun i=>finite (F i) (fm i) (fpos i)) φ φ0 φ1 ε he
  have kk : k+1-1=k := by omega
  rwa [kk] at low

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
