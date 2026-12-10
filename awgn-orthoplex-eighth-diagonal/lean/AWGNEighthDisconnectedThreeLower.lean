import AWGNSecondMixedPhysicalClosureFour
import AWGNDisconnectedThreeCensus

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot IndexedRank OriginData orthogBlocks countSites coordinates finSum gathered Walk codeGram)

set_option maxHeartbeats 1500000 in
theorem weighted_eighth_disconnected_three_lower {m n k : Nat}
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
    (disc : ¬HeavyConnected v HH)
    (dep : ¬AwgnFieldProjection.CoordinateIndependent (fun i : Fin HH.length=>v (HH.get i))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  classical
  let I : Fin 3→CentroidBlock m := fun i=>HH.get (Fin.cast three.symm i)
  let va := fun i=>v (I i)
  have hzI i : I i∈HH := HH.get_mem _
  have im i : I i∈centroidBlocks C := HS (hzI i)
  have ii (i j : Fin 3) (h : I i=I j) : i=j := by
    have e := nodup_list_get_inj Hn _ _ h
    exact Fin.ext (congrArg (fun i : Fin HH.length=>i.val) e)
  have i0 i : ω (I i)=0 := hz _ (hzI i)
  have iM i : coordSize (va i)=1 := by
    have h := mass _ (im i)
    rwa [i0,AwgnFieldToolkit.zero_add] at h
  have depI : ¬AwgnFieldProjection.CoordinateIndependent va := by
    intro H
    apply dep
    exact independent_rows_cast three _ H
  have px := all_singular_mixed_centroid_cross_nonpositive C hfull reg ho X hX T K cap w ω v h0 hw hv
  have dc : ¬ (∀ i j : Fin 3,Walk (codeGram va) i j) := by
    intro G
    apply disc
    intro i j
    let g := fun i : Fin 3=>Fin.cast three.symm i
    have mapping a b (H : Walk (codeGram va) a b) :
        Walk (codeGram (fun i : Fin HH.length=>v (HH.get i))) (g a) (g b) := by
      induction H with
      | zero => exact Walk.zero
      | @step u r h0 ne edge ih =>
        apply Walk.step ih
        · intro e
          exact ne (Fin.ext (congrArg (fun x : Fin HH.length=>x.val) e))
        · exact edge
    exact mapping (Fin.cast three i) (Fin.cast three j) (G _ _)
  obtain ⟨p,q,pq,qp,opp,rel,_,_⟩ := disconnected_dependent_three_is_pair_plus_singleton va
    (fun i=>centroid_heavy_self_positive _ (iM i))
    (fun i j ij=>px _ (im i) _ (im j) (fun e=>ij (ii i j e)) (i0 i)) depI dc
  let A : Fin 2→CentroidBlock m := fun i=>I (p (Fin.castAdd 1 i))
  let B := I (p 2)
  have aH i : A i∈HH := hzI _
  have bH : B∈HH := hzI _
  have am i : A i∈centroidBlocks C := HS (aH i)
  have bm : B∈centroidBlocks C := HS bH
  have az i : ω (A i)=0 := hz _ (aH i)
  have bz : ω B=0 := hz _ bH
  have Bd i : B≠A i := by
    intro E
    have Q := ii _ _ E
    have HE := congrArg q Q
    rw [pq,pq] at HE
    have J := congrArg Fin.val HE
    change 2=i.val at J
    omega
  have Flen : FF.length=k+1 := by omega
  let F := fun i : Fin (k+1)=>FF.get (Fin.cast Flen.symm i)
  have ff i : F i∈FF := FF.get_mem _
  have fm i : F i∈centroidBlocks C := FS (ff i)
  have fpos i : 0<ω (F i) := fp _ (ff i)
  have dis i j : A i≠F j := by
    intro E
    have H := az i
    rw [E] at H
    have P := fpos j
    grind only
  have FB i : F i≠B := by
    intro H
    have P := fpos i
    rw [H,bz] at P
    grind only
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
  have rb : ret B=0 := by
    have nf : ¬∃ r,F r=B := by rintro ⟨r,h⟩;exact FB r h
    simp only [ret,dite_eq_right nf]
  have h := actual_mixed_pair_singleton_lower_four C hfull reg ho X hX T
    A B F Bd (fun i j=>Ne.symm (dis j i)) FB am bm fm ret ra rb rf rank K hk0 ht hT cap
    w ω v (fun i j=>v (F i) j/ω (F i)) h0 hw (fun D Dm=>lim D Dm) mass az bz
    opp rel (fun i=>finite (F i) (fm i) (fpos i)) φ φ0 φ1
  have K : k+1-1=k := by omega
  simpa only [K] using h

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
