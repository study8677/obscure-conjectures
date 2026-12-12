import AWGNWeightedSpanningHeavyFamily
import AWGNEighthActualPairTriangleRegular
import AWGNActualSingularFamilyLocalTailsSingleton

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks countSites CoordinateIndependent VectorBlock)

set_option maxHeartbeats 2600000 in
theorem weighted_eighth_pair_triangle_singleton_lower {m n h f : Nat}
    {V : Fin m→Fin (n+4)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (X : Nat→Fin m→Fin (n+4)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (hk0 : 0≤K) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+4)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (finite : ∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges (fun t=>T t*B.center X t j) (v B j/ω B))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u)
    (HH FF : List (CentroidBlock m)) (Hn : HH.Nodup) (Fn : FF.Nodup)
    (HS : HH⊆centroidBlocks C) (FS : FF⊆centroidBlocks C)
    (hz : ∀ i∈HH,ω i=0) (fp : ∀ i∈FF,0<ω i) (len : HH.length=h) (fl : FF.length=f)
    (y : Fin h→Fin 4→R) (u : Fin h→R) (up : ∀ i,0<u i)
    (g : ∀ i j,dot (v (HH.get (Fin.cast len.symm i))) (v (HH.get (Fin.cast len.symm j)))=dot (y i) (y j))
    (nonac : ∀ i j,i≠j→dot (fun l=>y i l/u i) (fun l=>y j l/u j)≤0)
    {L₀ : List (VectorBlock R 4)} {O₀ : OriginData (fun i j=>y i j/u i) L₀} (C₀ : IndexedRank (fun i j=>y i j/u i) O₀)
    (OC : O₀.flatten.Perm (List.finRange h))
    (conn : ∀ D∈L₀,AwgnFieldProjection.ConnectedUnitBlock D) (OO : L₀.Pairwise orthogBlocks)
    (D0 : VectorBlock R 4) (r0 : C₀.regularBlocks=[D0]) (d1 : D0.count=1) (six : h=6)
    (A0 B0 : VectorBlock R 4) (sg : C₀.singularBlocks=[A0,B0])
    (sizes : (A0.count=2 ∧ B0.count=3) ∨ (A0.count=3 ∧ B0.count=2)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((((f+2:Nat):R))*(((f+2:Nat):R))-((f+2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  let S := C₀.singularBlocks
  have lens : S.length=2 := by simp [S,sg]
  have rk : S.length+3+1=h := by omega
  obtain ⟨D,dm,dz,V0,am0,az0,da0,DE0,dis0,ai0,orth0,l0,lp0,lm0,lz0,aff0,ti0,pick,ei⟩ :=
    actual_singular_family_local_tails_with_singleton_four (r:=3) (centroidBlocks C) HH Hn HS len ω v hz mass y u up g nonac
      C₀ OC conn OO D0 r0 d1 rk
  have pair_mem : ∃ X∈S, (X : VectorBlock R 4).count=2 := by
    rcases sizes with ⟨a2,b3⟩|⟨a3,b2⟩
    · exact ⟨A0,by simp [S,sg],a2⟩
    · exact ⟨B0,by simp [S,sg],b2⟩
  have tri_mem : ∃ X∈S, (X : VectorBlock R 4).count=3 := by
    rcases sizes with ⟨a2,b3⟩|⟨a3,b2⟩
    · exact ⟨B0,by simp [S,sg],b3⟩
    · exact ⟨A0,by simp [S,sg],a3⟩
  obtain ⟨P,pm,p2⟩ := pair_mem
  obtain ⟨Q,qm,q3⟩ := tri_mem
  obtain ⟨i,ip⟩ := List.get_of_mem pm
  obtain ⟨j,jq⟩ := List.get_of_mem qm
  have ni : i≠j := by
    intro h
    rw [h,jq] at ip
    have x := congrArg VectorBlock.count ip
    omega
  have cp : (S.get i).count=2 := by rw [ip,p2]
  have cq : (S.get j).count=3 := by rw [jq,q3]
  have rA : (S.get i).count-1+1=2 := by rw [cp]
  have rB : (S.get j).count-1+1=3 := by rw [cq]
  let ia := fun x : Fin 2=>Fin.cast rA.symm x
  let ib := fun x : Fin 3=>Fin.cast rB.symm x
  let A := fun x=>V0 i (ia x)
  let B := fun x=>V0 j (ib x)
  let lA := fun x=>l0 i (ia x)
  let lB := fun x=>l0 j (ib x)
  have Ai : Function.Injective A := fun a b h=>Fin.ext (congrArg (fun j : Fin ((S.get i).count-1+1)=>j.val) (ai0 i h))
  have Bi : Function.Injective B := fun a b h=>Fin.ext (congrArg (fun i : Fin ((S.get j).count-1+1)=>i.val) (ai0 j h))
  have lpA k : 0<lA k := lp0 _ _
  have lpB k : 0<lB k := lp0 _ _
  have lmB : finSum lB=1 := (cast_fin_sum rB.symm (l0 j)).trans (lm0 j)
  have cast_lz {d' : Nat} (k : Fin S.length) (eq : (S.get k).count-1+1=d') :
      coordinates (fun j=>v (V0 k (Fin.cast eq.symm j))) (fun i=>l0 k (Fin.cast eq.symm i))=(fun _=>0) := by
    funext j
    let s := fun q=>l0 k q*v (V0 k q) j
    change finSum (fun k : Fin d'=>s (Fin.cast eq.symm k))=0
    exact (cast_fin_sum eq.symm s).trans (congrFun (lz0 k) j)
  have lzA : coordinates (fun i=>v (A i)) lA=(fun _=>0) := cast_lz i rA
  have lzB : coordinates (fun i=>v (B i)) lB=(fun _=>0) := cast_lz j rB
  have affB (a : Fin 3→R) (sum : finSum a=0) (hx : coordinates (fun i=>v (B i)) a=(fun _=>0)) k : a k=0 := by
    let a' := fun i=>a (Fin.cast rB i)
    have ss : finSum a'=0 := (cast_fin_sum rB a).trans sum
    have xx : coordinates (fun i=>v (V0 j i)) a'=(fun _=>0) := by
      funext h
      let f := fun i=>a i*v (V0 j (ib i)) h
      have T := cast_fin_sum rB f
      have e : (fun i=>f (Fin.cast rB i))=(fun i=>a' i*v (V0 j i) h) := by
        funext i
        simp only [f,ib,a',Fin.cast_cast,Fin.cast_refl,id]
      rw [e] at T
      exact T.trans (congrFun hx h)
    have H := aff0 j a' ss xx (ib k)
    simpa only [a',ib,Fin.cast_cast,Fin.cast_refl,id] using H
  have Ti : CoordinateIndependent (fun i : Fin 2=>v (B i.succ)) := by
    have h : 2=(S.get j).count-1 := by rw [cq]
    have T := independent_rows_cast h (fun i=>v (V0 j i.succ)) (ti0 j)
    have e (i : Fin 2) : (Fin.cast h i).succ=ib i.succ := Fin.ext rfl
    simpa only [e,B] using T
  let F := fun i : Fin f=>FF.get (Fin.cast fl.symm i)
  let vf := fun i j=>v (F i) j/ω (F i)
  have fm i : F i∈centroidBlocks C := FS (FF.get_mem _)
  have fpos i : 0<ω (F i) := fp _ (FF.get_mem _)
  have fa t k : F t≠A k := by
    intro E
    have H := az0 i (ia k)
    change ω (A k)=0 at H
    have p := fpos t
    rw [E,H] at p
    grind only
  have fb k t : F k≠B t := by
    intro E
    have H := az0 j (ib t)
    change ω (B t)=0 at H
    have p := fpos k
    rw [E,H] at p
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
  obtain ⟨τ,_,lower⟩ := eighth_actual_pair_triangle_regular_subsequence C full reg ho
    (fun t=>X (σ t)) (fun i j=>LL _ _ (hX i j)) (fun t=>T (σ t)) A B D F Ai Bi (fun a b=>dis0 i j ni (ia a) (ib b))
    (fun k=>da0 i (ia k)) (fun k=>da0 j (ib k)) df fa fb fj
    (fun a=>am0 i (ia a)) (fun b=>am0 j (ib b)) dm fm rank K hk0 (fun t=>ht _) hT' (fun t=>cap _)
    (fun t=>w (σ t)) ω v vf (fun t=>h0 _) (fun D dh=>LL _ _ (hw D dh)) (fun D dh j=>LL _ _ (lim D dh j))
    mass (fun k=>az0 i (ia k)) (fun k=>az0 j (ib k)) dz lA lpA lzA lB lpB lmB lzB affB Ti
    (fun a b=>orth0 i j ni (ia a) (ib b)) (fun k=>DE0 i (ia k)) (fun k=>DE0 j (ib k))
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
