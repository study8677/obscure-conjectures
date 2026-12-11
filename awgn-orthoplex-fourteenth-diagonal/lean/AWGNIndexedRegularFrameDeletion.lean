import AWGNGenericRegularFrameDeletion

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates countSites gathered CoordinateIndependent IndexedRank OriginData orthogBlocks)

set_option maxHeartbeats 2200000 in
theorem lower_after_deleting_indexed_regular_frame {m h p n d : Nat}
    {V : Fin m→Fin h→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (ho : L.Pairwise orthogBlocks)
    (regular_count : countSites C.regularBlocks=p) (ms : p+n=m) (hs : p+d=h)
    (X : Nat→Fin m→Fin h→R) (T : Nat→R) (K LB : R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1) (vu : ∀ i,dot (V i) (V i)=1)
    (vo : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (lower : ∀ (Y : Nat→Fin n→Fin d→R) (U : Nat→R) (K : R),
      DivergesPositively U → (∀ t,0<U t) → 0≤K →
      (∀ t i,dot (Y t i) (Y t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Y t i) (Y t j)≤K) →
      ∀ (ψ : R→R),(∀ u,0≤ψ u)→(∀ u,1+u≤ψ u)→
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→LB-ε≤orderedTangentEnergy ψ (U t*U t) (Y t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→LB-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  let Ro := C.regularOrigins
  let So := C.singularOrigins
  obtain ⟨part,_,_,_⟩ := indexed_rank_whole_geometry C ho
  have full' : (Ro.flatten++So.flatten).Perm (List.finRange m) := part.symm.trans full
  obtain ⟨rp,sp,ssep⟩ := List.nodup_append.mp (full'.symm.nodup (List.nodup_finRange m))
  have plen : Ro.flatten.length=p := (AwgnFieldProjection.origin_flatten_length Ro).trans regular_count
  have slen : So.flatten.length=n := by
    have H := full'.length_eq
    rw [List.length_append,plen,List.length_finRange] at H
    omega
  let τ := fun i : Fin p=>Ro.orderedIx (Fin.cast regular_count.symm i)
  let ι := fun i : Fin n=>So.flatten.get (Fin.cast slen.symm i)
  have nr : (List.ofFn Ro.orderedIx).Nodup := by rw [Ro.orderedIx_list];exact rp
  have τi i j (e : τ i=τ j) : i=j := by
    have H := injective_ofFn_nodup Ro.orderedIx nr _ _ e
    exact Fin.ext (congrArg (fun z : Fin (countSites C.regularBlocks)=>z.val) H)
  have ιi i j (e : ι i=ι j) : i=j :=
    Fin.ext (congrArg (fun z : Fin So.flatten.length=>z.val) (nodup_list_get_inj sp _ _ e))
  have trot i : τ i∈Ro.flatten := by rw [←Ro.orderedIx_list];exact List.mem_ofFn.mpr ⟨_,rfl⟩
  have srot i : ι i∈So.flatten := So.flatten.get_mem _
  have ri : CoordinateIndependent (fun i=>V (Ro.orderedIx i)) := by
    have H : (fun i=>V (Ro.orderedIx i))=gathered C.regularBlocks := (funext Ro.orderedIx_gathered).symm
    rw [H]
    exact (C.split_kept_independence ho).1
  have ind : CoordinateIndependent (fun i=>V (τ i)) :=
    independent_rows_cast regular_count.symm (fun i=>V (Ro.orderedIx i)) ri
  have ort i j : dot (V (τ i)) (V (ι j))=0 := by
    obtain ⟨A,am,k,Ae⟩ := AwgnFieldProjection.origin_mem_recovers Ro _ (trot i)
    obtain ⟨B,bm,l,Be⟩ := AwgnFieldProjection.origin_mem_recovers So _ (srot j)
    rw [←Ae,←Be]
    exact (C.split_orthogonality ho).2.2 A am B bm k l
  let V' := fun i j=>V i (Fin.cast hs j)
  let X' := fun t i j=>X t i (Fin.cast hs j)
  have sVo (i j : Fin p) (ne : i≠j) : dot (V' (τ i)) (V' (τ j))≤0 := by
    dsimp [V']
    rw [dot_cast_family]
    exact vo _ _ (fun e=>ne (τi _ _ e))
  have sOrt (i : Fin p) (j : Fin n) : dot (V' (τ i)) (V' (ι j))=0 := by dsimp [V'];rw [dot_cast_family];exact ort i j
  have conv := lower_after_deleting_regular_labels V' X' T K LB (fun i j=>hX i _)
    hT ht hk (fun t i=>(dot_cast_family hs _ _).trans (hu t i)) (fun i=>(dot_cast_family hs _ _).trans (vu i))
    (fun t i j ne=>by dsimp [X'];rw [dot_cast_family];exact cap t i j ne)
    τ ι τi ιi (fun i j=>ssep _ (trot i) _ (srot j)) (independent_coordinate_cast hs _ ind) sVo sOrt
    φ hφ0 hφ1 lower
  have energy t : orderedTangentEnergy φ (T t*T t) (X' t)=orderedTangentEnergy φ (T t*T t) (X t) := by
    unfold orderedTangentEnergy
    congr 1
    funext i
    congr 1
    funext j
    by_cases h : i=j
    · simp [h]
    · simp only [h,ite_false,X',dot_cast_family]
  simpa only [energy] using conv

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
