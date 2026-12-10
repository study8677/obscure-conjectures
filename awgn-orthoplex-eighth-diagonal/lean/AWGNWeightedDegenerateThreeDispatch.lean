import AWGNWeightedFourResidualDispatch
import AWGNOwnedDegenerateActualClosure

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot IndexedRank OriginData orthogBlocks countSites)

set_option maxHeartbeats 1800000 in
theorem weighted_degenerate_three_dispatch {m n k : Nat}
    {V : Fin m→Fin (n+2)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (hRank : C.singularCount=k+2)
    (X : Nat→Fin m→Fin (n+2)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (hk0 : 0≤K) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+2)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (finite : ∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges
      (fun t=>T t*B.center X t j) (v B j/ω B))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u)
    (res : WeightedDegenerateThreeResidual (centroidBlocks C) k ω v) :
    (∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t)) := by
  classical
  obtain ⟨HH,FF,Hn,Fn,HS,FS,hz,fp,lens,three,P,pm,Q,qm,pq,pa,qa,pp,qp,opp⟩ := res
  let Z : Fin 3→CentroidBlock m := fun i=>HH.get (Fin.cast three.symm i)
  have zm i : Z i∈HH := HH.get_mem _
  have zi (i j : Fin 3) (h : Z i=Z j) : i=j := by
    have e := nodup_list_get_inj Hn _ _ h
    exact Fin.ext (congrArg (fun i : Fin HH.length=>i.val) e)
  obtain ⟨i₀,ie₀⟩ := List.get_of_mem pm
  obtain ⟨j₀,je₀⟩ := List.get_of_mem qm
  let i := Fin.cast three i₀
  let j := Fin.cast three j₀
  have ie : Z i=P := ie₀
  have je : Z j=Q := je₀
  have ij : i≠j := fun h=>pq (ie.symm.trans (h ▸ je))
  have ijv : i.val≠j.val := fun h=>ij (Fin.ext h)
  let l : Fin 3 := ⟨3-i.val-j.val,by omega⟩
  have il : i≠l := by
    intro e
    have h := congrArg Fin.val e
    dsimp [l] at h
    omega
  have jl : j≠l := by
    intro e
    have h := congrArg Fin.val e
    dsimp [l] at h
    omega
  have coverH (r : Fin 3) : r=i ∨ r=j ∨ r=l := by
    by_cases e : r=i
    · exact Or.inl e
    · right
      by_cases q : r=j
      · exact Or.inl q
      · right
        have a : r.val≠i.val := fun e'=>e (Fin.ext e')
        have b : r.val≠j.val := fun q'=>q (Fin.ext q')
        apply Fin.ext
        dsimp [l]
        omega
  let A : Fin 2→CentroidBlock m := fun r=>if r=0 then Z i else Z j
  let B := Z l
  have a0 : A 0=P := by simpa [A] using ie
  have a1 : A 1=Q := by simpa [A] using je
  have amH r : A r∈HH := by dsimp [A];split <;> exact zm _
  have bmH : B∈HH := zm _
  have am r : A r∈centroidBlocks C := HS (amH r)
  have bm : B∈centroidBlocks C := HS bmH
  have ab r : A r≠B := by
    dsimp [A,B]
    split
    · exact fun e=>il (zi _ _ e)
    · exact fun e=>jl (zi _ _ e)
  have Flen : FF.length=k-1 := by omega
  let F := fun r : Fin (k-1)=>FF.get (Fin.cast Flen.symm r)
  have ff r : F r∈FF := FF.get_mem _
  have fm r : F r∈centroidBlocks C := FS (ff r)
  have fpos r : 0<ω (F r) := fp _ (ff r)
  have af r s : A r≠F s := by
    intro e
    have h := hz (A r) (amH r)
    rw [e] at h
    have q := fpos s
    grind only
  have bf s : B≠F s := by
    intro e
    have h := hz B bmH
    rw [e] at h
    have q := fpos s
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
  have cov D (dm : D∈centroidBlocks C) (da : ∀ a,D≠A a) (db : D≠B) : ∃ r,F r=D := by
    have H := equal_length_nodup_subset_cover _ _ HFn HFsub HFlen dm
    rcases List.mem_append.mp H with h|h
    · obtain ⟨t,ht⟩ := List.get_of_mem h
      have e : Z (Fin.cast three t)=D := ht
      rcases coverH (Fin.cast three t) with h|h|h
      · rw [h] at e
        exact False.elim (da 0 (e.symm.trans (by simp [A])))
      · rw [h] at e
        exact False.elim (da 1 (e.symm.trans (by simp [A])))
      · rw [h] at e
        exact False.elim (db e.symm)
    · obtain ⟨t,ht⟩ := List.get_of_mem h
      exact ⟨Fin.cast Flen t,ht⟩
  have fj a b (E : F a=F b) : a=b := by
    have h := nodup_list_get_inj Fn _ _ E
    exact Fin.ext (congrArg (fun q : Fin FF.length=>q.val) h)
  let ret := fun D=>if h : ∃ r,F r=D then (Classical.choose h).succ else 0
  have ra a : ret (A a)=0 := by
    have nf : ¬∃ r,F r=A a := by rintro ⟨r,h⟩;exact af a r h.symm
    simp only [ret,dite_eq_right nf]
  have rb : ret B=0 := by
    have nf : ¬∃ r,F r=B := by rintro ⟨r,h⟩;exact bf r h.symm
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
  have lmD D (dm : D∈centroidBlocks C) t :
      RealConverges (fun s=>w s D*centroidCodeScaled X T s D t) (v D t) := by
    have H := hv D dm t
    unfold centroidCodeScaled
    have E : (fun s=>w s D*(T s*D.center X s t))=(fun s=>w s D*T s*D.center X s t) := by funext s;grind only
    rwa [E]
  have mp D (dm : D∈HH) : coordSize (v D)=1 := by
    have h := mass D (HS dm)
    rw [hz D dm,AwgnFieldToolkit.zero_add] at h
    exact h
  have px := all_singular_mixed_centroid_cross_nonpositive C hfull reg ho X hX T K cap w ω v h0 hw hv
  have dif : A 0≠A 1 := by rw [a0,a1];exact pq
  have cross r : dot (v (A r)) (v B)≤0 := px _ (am r) _ bm (ab r) (hz _ (amH r))
  have aOff : dot (v (A 0)) (v (A 1))≤0 := px _ (am 0) _ (am 1) dif (hz _ (amH 0))
  have kEq : k-1+1=k := by omega
  intro ε he
  have low := all_singular_degenerate_three_lower C hfull reg ho X hX T A B F ab af bf am bm fm ret ra rb rf cov rank
    K hk0 ht hT cap (fun t a=>w t (A a)) (fun t=>w t B) (fun t a=>h0 t (A a)) (fun t=>h0 t B)
    (fun a=>by have h:=hw (A a) (am a);rwa [hz _ (amH a)] at h)
    (by have h:=hw B bm;rwa [hz _ bmH] at h)
    (fun a=>v (A a)) (v B) (fun r t=>v (F r) t/ω (F r))
    (fun a=>mp _ (amH a)) (mp _ bmH)
    (⟨pa,qa,pp,qp,by simpa only [a0,a1] using opp⟩) cross aOff
    (fun a=>lmD (A a) (am a)) (lmD B bm) (fun a=>finite (F a) (fm a) (fpos a)) φ φ0 φ1 ε he
  rwa [kEq] at low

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
