import AWGNWeightedSpanningHeavyFamily
import AWGNTenthActualTwoPairsTriangleSingletonEnergy
import AWGNEighthActualThreePairsSingletonEnergy
import AWGNActualSingularFamilyWithSingletonFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent VectorBlock joinVectors)

theorem positive_affine_dependency_tail_independent {k d : Nat} (V : Fin (k+1)→Fin d→R)
    (l : Fin (k+1)→R) (lp : 0<l 0) (lm : finSum l=1) (lz : coordinates V l=(fun _=>0))
    (aff : ∀ c : Fin (k+1)→R,finSum c=0→coordinates V c=(fun _=>0)→∀ i,c i=0) :
    CoordinateIndependent (fun i : Fin k=>V i.succ) := by
  intro c cz i
  let C : Fin (k+1)→R := Fin.cases 0 c
  let M := finSum C
  let W := fun j=>C j-M*l j
  have WS : finSum W=0 := by
    change finSum (fun j=>C j-M*l j)=0
    rw [AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_scale,lm]
    change M-M*(1:R)=0
    grind only
  have CZ : coordinates V C=(fun _=>0) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ]
    change 0*V 0 j+finSum (fun i=>c i*V i.succ j)=0
    rw [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add]
    exact cz j
  have WZ : coordinates V W=(fun _=>0) := by
    funext j
    have E : (fun i=>W i*V i j)=(fun i=>C i*V i j-M*(l i*V i j)) := by
      funext i;dsimp only [W];grind only
    unfold coordinates
    rw [E,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_scale]
    change coordinates V C j-M*coordinates V l j=0
    rw [CZ,lz]
    grind only
  have Z := aff W WS WZ 0
  change 0-M*l 0=0 at Z
  have M0 : M=0 := by
    have nz : l 0≠0 := by grind only
    have eq : M*l 0=0 := by grind only
    have q := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) nz
    have E := congrArg (fun z : R=>z*(1/l 0)) eq
    grind only
  have U := aff W WS WZ i.succ
  change c i-M*l i.succ=0 at U
  rw [M0] at U
  grind only

set_option maxHeartbeats 7000000 in
theorem weighted_tenth_two_pairs_triangle_singleton_lower {m n h f : Nat}
    {V : Fin m→Fin (n+5)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (X : Nat→Fin m→Fin (n+5)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (hk0 : 0≤K) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+5)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (finite : ∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges (fun t=>T t*B.center X t j) (v B j/ω B))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u)
    (HH FF : List (CentroidBlock m)) (Hn : HH.Nodup) (Fn : FF.Nodup)
    (HS : HH⊆centroidBlocks C) (FS : FF⊆centroidBlocks C)
    (hz : ∀ i∈HH,ω i=0) (fp : ∀ i∈FF,0<ω i) (len : HH.length=h) (fl : FF.length=f)
    (y : Fin h→Fin 5→R) (u : Fin h→R) (up : ∀ i,0<u i)
    (g : ∀ i j,dot (v (HH.get (Fin.cast len.symm i))) (v (HH.get (Fin.cast len.symm j)))=dot (y i) (y j))
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L₀ : List (VectorBlock R 5)} {O₀ : OriginData (fun i j=>y i j/u i) L₀} (C₀ : IndexedRank (fun i j=>y i j/u i) O₀)
    (OC : O₀.flatten.Perm (List.finRange h))
    (conn : ∀ D∈L₀,AwgnFieldProjection.ConnectedUnitBlock D) (OO : L₀.Pairwise orthogBlocks)
    (D0 : VectorBlock R 5) (r0 : C₀.regularBlocks=[D0]) (d1 : D0.count=1) (eight : h=8) (three : C₀.singularCount=3)
    (E0 : VectorBlock R 5) (eS : E0∈C₀.singularBlocks) (e3 : E0.count=3)
    (pairs : ∀ B∈C₀.singularBlocks,B≠E0→B.count=2) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((3+f:Nat):R))*(((3+f:Nat):R))-((3+f:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  let S := C₀.singularBlocks
  have lens : S.length=3 := C₀.anchor_count.2.trans three
  have rk : S.length+4+1=h := by omega
  obtain ⟨D,dm,dz,A0,am0,az0,da0,DE0,dis0,ai0,orth0,l0,lp0,lm0,lz0,aff0,_,_⟩ :=
    actual_singular_family_rank_labels_with_singleton_five (r:=4) (centroidBlocks C) HH Hn HS len ω v hz mass y u up g nonac
      C₀ OC conn OO D0 r0 d1 rk
  obtain ⟨d,ed⟩ := List.get_of_mem eS
  let z : Fin 3 := Fin.cast lens d
  let idx := fun i : Fin 2=>Fin.cast lens.symm (spare_two_of_three z i)
  have dzEq : Fin.cast lens.symm z=d := by simp [z]
  have idxNe i : idx i≠d := by
    intro e
    have N := spare_two_of_three_avoids z i
    apply N
    have q := congrArg (Fin.cast lens) e
    simpa [idx,z] using q
  have pairS : S.Pairwise orthogBlocks :=
    (List.pairwise_append.mp (indexed_rank_whole_geometry C₀ OO).2.1).2.1
  have sn : S.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j il jl ij E
    have H := List.pairwise_iff_getElem.mp pairS i j il jl ij
    rw [←E] at H
    have hm : S[i]∈L₀ := C₀.whole_reorder.symm.subset (List.mem_append_right _ (List.getElem_mem il))
    have hc := conn _ hm
    let p : Fin S[i].count := ⟨0,hc.nonempty⟩
    have Z := H p p
    have U := hc.unit p
    grind only
  have eq i : (S.get (idx i)).count-1+1=2 := by
    have Ee : S.get (idx i)≠E0 := fun E=>idxNe i (nodup_list_get_inj sn _ _ (E.trans ed.symm))
    rw [pairs _ (S.get_mem (idx i)) Ee]
  have eqB : (S.get d).count-1+1=3 := by rw [ed,e3]
  let I := fun i (j : Fin 2)=>Fin.cast (eq i).symm j
  let J := fun j : Fin 3=>Fin.cast eqB.symm j
  let A := fun i j=>A0 (idx i) (I i j)
  let B := fun j=>A0 d (J j)
  let l := fun i j=>l0 (idx i) (I i j)
  let b := fun j=>l0 d (J j)
  have indi {i j : Fin 2} (h : idx i=idx j) : i=j := by
    apply spare_two_of_three_injective z
    simpa [idx] using congrArg (Fin.cast lens) h
  have Ai i : Function.Injective (A i) := fun a b h=>Fin.ext
    (congrArg (fun j : Fin ((S.get (idx i)).count-1+1)=>j.val) (ai0 (idx i) h))
  have Bi : Function.Injective B := fun a b h=>Fin.ext
    (congrArg (fun j : Fin ((S.get d).count-1+1)=>j.val) (ai0 d h))
  have dis i j (ne : i≠j) a b : A i a≠A j b := dis0 _ _ (fun h=>ne (indi h)) _ _
  have ab i j k : A i j≠B k := dis0 _ _ (idxNe i) _ _
  have lp i j : 0<l i j := lp0 _ _
  have lz i : coordinates (fun j=>v (A i j)) (l i)=(fun _=>0) := by
    funext j
    let s := fun q=>l0 (idx i) q*v (A0 (idx i) q) j
    change finSum (fun k : Fin 2=>s (Fin.cast (eq i).symm k))=0
    exact (cast_fin_sum (eq i).symm s).trans (congrFun (lz0 (idx i)) j)
  have bLm : finSum b=1 := (cast_fin_sum eqB.symm _).trans (lm0 d)
  have bLz : coordinates (fun i=>v (B i)) b=(fun _=>0) := by
    funext j
    let s := fun q=>l0 d q*v (A0 d q) j
    change finSum (fun k : Fin 3=>s (Fin.cast eqB.symm k))=0
    exact (cast_fin_sum eqB.symm s).trans (congrFun (lz0 d) j)
  have aff : ∀ c : Fin 3→R,finSum c=0→coordinates (fun i=>v (B i)) c=(fun _=>0)→∀ i,c i=0 := by
    intro c cs cz i
    let t := fun j=>c (Fin.cast eqB j)
    have ts : finSum t=0 := (cast_fin_sum eqB c).trans cs
    have tz : coordinates (fun i=>v (A0 d i)) t=(fun _=>0) := by
      funext j
      let q := fun k=>t k*v (A0 d k) j
      change finSum q=0
      rw [←cast_fin_sum eqB.symm q]
      simpa only [q,t,Fin.cast_cast,Fin.cast_refl,id,B,J,coordinates] using congrFun cz j
    simpa only [t,J,Fin.cast_cast,Fin.cast_refl,id] using aff0 d t ts tz (J i)
  have bI : CoordinateIndependent (fun i : Fin 2=>v (B i.succ)) :=
    positive_affine_dependency_tail_independent _ b (lp0 d (J 0)) bLm bLz aff
  have aI : CoordinateIndependent (fun i : Fin 2=>v (A i 0)) := by
    apply AwgnFieldProjection.orthogonal_independent
    · intro i hz
      have M := mass _ (am0 (idx i) (I i 0))
      rw [az0 _ _,AwgnFieldToolkit.zero_add] at M
      have p := centroid_heavy_self_positive (v (A i 0)) M
      grind only
    · intro i j ne
      exact orth0 _ _ (fun e=>ne (indi e)) _ _
  have ei : CoordinateIndependent (joinVectors (fun i : Fin 2=>v (B i.succ)) (fun i : Fin 2=>v (A i 0))) :=
    AwgnFieldProjection.independent_orthogonal_join _ _ bI aI (fun i j=>orth0 d (idx j) (Ne.symm (idxNe j)) _ _)
  let F := fun i : Fin f=>FF.get (Fin.cast fl.symm i)
  let vf := fun i j=>v (F i) j/ω (F i)
  have fm i : F i∈centroidBlocks C := FS (FF.get_mem _)
  have fpos i : 0<ω (F i) := fp _ (FF.get_mem _)
  have fd i j k : F i≠A j k := by
    intro E
    have H := az0 (idx j) (I j k)
    change ω (A j k)=0 at H
    have p := fpos i
    rw [E,H] at p
    grind only
  have fb i j : F i≠B j := by
    intro E
    have p := fpos i
    rw [E,show ω (B j)=0 from az0 d (J j)] at p
    grind only
  have df i : D≠F i := by
    intro e
    have H := fpos i
    rw [←e,dz] at H
    grind only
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
  apply eventual_lower_via_subsequence (fun t=>orderedTangentEnergy φ (T t*T t) (X t))
  intro σ ss
  let LL := fun (Y : Nat→R) (a : R) (h : RealConverges Y a)=>limit_along_strict_steps Y a h σ ss
  have hT' : DivergesPositively (fun t=>T (σ t)) := by
    intro a
    obtain ⟨N,H⟩ := hT a
    exact ⟨N,fun t ht=>H (σ t) (Nat.le_trans ht (AwgnBisection.strict_steps_ge_id σ ss t))⟩
  obtain ⟨τ,_,lower⟩ := tenth_actual_two_pairs_triangle_singleton_energy_subsequence C full reg ho
    (fun t=>X (σ t)) (fun i j=>LL _ _ (hX i j)) (fun t=>T (σ t)) A B D F dm (fun i j=>da0 (idx i) (I i j)) df Ai Bi
    (fun i=>da0 d (J i)) ab fb dis fd fj (fun i j=>am0 (idx i) (I i j)) fm (fun i=>am0 d (J i))
    rank K hk0 (fun t=>ht _) hT' (fun t=>cap _)
    (fun t=>w (σ t)) ω v vf (fun t=>h0 _) (fun D dh=>LL _ _ (hw D dh)) (fun D dh j=>LL _ _ (lim D dh j))
    mass (fun i j=>az0 (idx i) (I i j)) dz (fun i=>DE0 (idx i) (I i 0)) l lp lz
    (fun i=>DE0 d (J i.succ)) (fun i=>az0 d (J i)) b (fun i=>lp0 d (J i)) bLm bLz aff ei
    (fun i j=>LL _ _ (finite _ (fm i) (fpos i) j)) φ φ0 φ1
  exact ⟨τ,lower⟩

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
