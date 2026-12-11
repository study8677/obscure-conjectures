import AWGNFifthDiagonalStructure

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock
  orthogBlocks swapPivot swap_self)

theorem rank_regular_singleton_orthogonal {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hp : O.flatten.Perm (List.finRange m)) (ho : L.Pairwise orthogBlocks)
    (hs : countSites C.regularBlocks=1) :
    ∃ i,∀ j,j≠i→dot (V j) (V i)=0 := by
  have H := (AwgnFieldProjection.origin_flatten_length C.regularOrigins).trans hs
  obtain ⟨i,W⟩ := List.length_eq_one_iff.mp H
  obtain ⟨B,Bm,b,Be⟩ := AwgnFieldProjection.origin_mem_recovers C.regularOrigins i (by simp [W])
  have A := C.origin_partition
  have P := A.symm.trans hp
  rw [W] at P
  refine ⟨i,fun j ji=>?_⟩
  have J := P.symm.subset (List.mem_finRange j)
  have J' : j∈C.tailOrigins.flatten++C.anchors := by
    simpa [List.cons_append,ji] using J
  have Ms := C.singular_only_origin_partition.symm.subset J'
  obtain ⟨D,Dm,d,De⟩ := AwgnFieldProjection.origin_mem_recovers C.singularOrigins j Ms
  rw [←De,←Be,AwgnFieldProjection.dot_comm]
  exact (C.split_orthogonality ho).2.2 B Bm D Dm b d

theorem fifth_diagonal_remove_regular_singleton {r : Nat} (hr : 5≤r)
    (X : Nat→Fin ((r+r)+1)→Fin ((r+2)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (i : Fin ((r+r)+1)) (hsmall : ∀ j,j≠i→RealConverges (fun t=>dot (X t j) (X t i)) 0)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  let p := swapPivot 0 i
  have iv : ∀ j,p (p j)=j := swap_self _ _
  have p0 : p 0=i := by simp [p,swapPivot]
  let Z := fun t j=>X t (p j)
  have zcap t j l (ne : j≠l) :
      (T t*T t)*dot (Z t j) (Z t l)≤K :=
    cap t _ _ (fun E=>ne ((iv j).symm.trans ((congrArg p E).trans (iv l))))
  have sm (j : Fin (r+r)) : RealConverges (fun t=>dot (Z t j.succ) (Z t 0)) 0 := by
    have ne : p j.succ≠i := by
      rw [←p0]
      intro E
      exact Fin.succ_ne_zero j ((iv j.succ).symm.trans ((congrArg p E).trans (iv 0)))
    simpa only [Z,p0] using hsmall _ ne
  intro ε he
  obtain ⟨N,H⟩ := fifth_diagonal_singleton_at_zero hr Z T K hT ht hk
    (fun t j=>hu t (p j)) zcap sm φ hφ0 hφ1 ε he
  refine ⟨N,fun t tN=>?_⟩
  have J := H t tN
  have Eq := ordered_energy_reindex (X t) φ (T t*T t) p p iv iv id id (fun _=>rfl) (fun _=>rfl)
  change orderedTangentEnergy φ (T t*T t) (Z t)=orderedTangentEnergy φ (T t*T t) (X t) at Eq
  rwa [Eq] at J

/-- Fifth-diagonal geometric lower bound reduced to the single singular
triple case. Lower ranks and the one-singleton case are discharged. -/
theorem fifth_diagonal_reduce_to_single_triple {r : Nat} (hr : 5≤r)
    (X : Nat→Fin ((r+r)+1)→Fin ((r+2)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (trip : ∀ (V : Fin ((r+r)+1)→Fin ((r+2)+1)→R)
      (Z : Nat→Fin ((r+r)+1)→Fin ((r+2)+1)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R ((r+2)+1))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange ((r+r)+1)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) → C.singularCount=r → C.regularBlocks=[] →
      (∃ P B Q,C.singularBlocks=P++B::Q ∧ B.count=3 ∧ ∀ b∈P++Q,b.count=2) →
      ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
          orderedTangentEnergy φ (U t*U t) (Z t)) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply eventual_lower_via_subsequence
  intro ζ hζ
  obtain ⟨σ,hσ,V,hV⟩ := AwgnSphere.unit_sphere_code_subsequence (fun t=>X (ζ t)) (fun t=>hu (ζ t))
  let q := fun t=>ζ (σ t)
  let Z := fun t=>X (q t)
  let U := fun t=>T (q t)
  let s := fun t=>U t*U t
  have hU : DivergesPositively U :=
    divergence_along_strict_steps _ (divergence_along_strict_steps _ hT ζ hζ) σ hσ
  have hUp t : 0<U t := ht (q t)
  have hZu t i : dot (Z t i) (Z t i)=1 := hu (q t) i
  have hZcap t i j (ne : i≠j) : s t*dot (Z t i) (Z t j)≤K := cap (q t) i j ne
  have sd := positive_divergence_square U hU
  have sp t : 0<s t := AwgnFieldToolkit.mul_pos (hUp t) (hUp t)
  have sg : AwgnSphere.TendsPositiveInfinity s := by
    intro M
    obtain ⟨N,H⟩ := sd M
    exact ⟨N,fun t ht=>AwgnFieldToolkit.le_of_lt (H t ht)⟩
  obtain ⟨vunit,voff⟩ := AwgnSphere.converging_unit_code_limit Z V s K hk hZu hV sg
    (fun i j ne=>⟨0,fun t _=>hZcap t i j ne⟩)
  obtain ⟨L,O,hPerm,hConn,ho⟩ := AwgnFieldProjection.unrestricted_components V vunit voff
  obtain ⟨C⟩ := AwgnFieldProjection.rank_origins_exists O hConn
  have Hn := hPerm.symm.nodup (List.nodup_finRange _)
  have Hc := hPerm.length_eq
  rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at Hc
  have Hcount : countSites L=((r+2)+1)+(r-2) := by omega
  have Hdk : (r+2)+1≤(r-2)+5 := by omega
  have Hk : 1<r-2 := by omega
  refine ⟨σ,?_⟩
  rcases AwgnFieldProjection.fifth_rank_branches C Hcount Hdk ho with H|H|H
  · exact physical_rank_k_ordered_energy C Hcount H Hk ho vunit hConn Hn voff Z hV s K hk sp hZcap φ hφ0 hφ1
  · exact physical_rank_one_ordered_energy C Hcount H Hk ho vunit Hn hConn voff Z hV s K hk sp hZcap sd φ hφ0 hφ1
  · have Hr : C.singularCount=r := by omega
    rcases AwgnFieldProjection.fifth_rank_single_extra C (by omega) (fun b hb=>(hConn b hb).nonempty) with S|G
    · obtain ⟨i,hi⟩ := rank_regular_singleton_orthogonal C hPerm ho S.1
      exact fifth_diagonal_remove_regular_singleton hr Z U K hU hUp hk hZu hZcap i
        (fun j ji=>by have Y := limit_dot _ _ _ _ (hV j) (hV i); rwa [hi j ji] at Y)
        φ hφ0 hφ1
    · exact trip V Z U hU hUp hZu hZcap vunit voff hV L O C hPerm ho hConn Hr G.1 G.2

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
