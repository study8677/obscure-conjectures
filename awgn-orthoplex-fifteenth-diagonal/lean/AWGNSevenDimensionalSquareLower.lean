import AWGNPairedOriginEnumeration

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock ConnectedUnitBlock orthogBlocks countSites)

set_option maxHeartbeats 900000 in
theorem paired_origin_lower_square_scale
    (V : Fin 10→Fin 7→R) (L : List (VectorBlock R 7)) (O : OriginData V L)
    (C : IndexedRank V O) (hPerm : O.flatten.Perm (List.finRange 10))
    (ho : L.Pairwise orthogBlocks)
    (hsing : C.singularCount=5) (hc : ∀ b∈L,b.count=2)
    (X : Nat→Fin 10→Fin 7→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (hu : ∀ i,dot (V i) (V i)=1)
    (hunit : ∀ t i,dot (X t i) (X t i)=1)
    (T : Nat→R) (K : R) (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→24-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  have len : O.flatten.length=10 := hPerm.length_eq.trans List.length_finRange
  have count : countSites L=2*C.singularCount := by
    rw [AwgnFieldProjection.origin_flatten_length] at len
    rw [len,hsing]
  have anti := AwgnFieldProjection.saturated_rank_antipodes C count (fun b hb=>by rw [hc b hb];omega)
  obtain ⟨P,pflat,pa,po⟩ := split_pair_origins O ho anti
  have plen : P.length=5 := by
    rw [←pflat,pair_flatten_length] at len
    omega
  let e := fun i : Fin 5=>P.get (Fin.cast plen.symm i)
  let ix : Fin 10→Fin 10 := fun i=>Fin.addCases (motive:=fun _=>Fin 10)
    (fun j : Fin 5=>(e j).1) (fun j : Fin 5=>(e j).2) i
  have xlist : List.ofFn ix=P.map Prod.fst++P.map Prod.snd := by
    have eL : List.ofFn e=P := by
      unfold e
      rw [ofFn_fin_cast]
      exact List.ofFn_getElem
    change List.ofFn (n:=5+5) ix=_
    rw [List.ofFn_add (n:=5) (m:=5)]
    have l : (fun i : Fin 5=>ix (i.castLE (Nat.le_add_right 5 5)))=(fun i=>(e i).1) := by
      funext i
      have C : i.castLE (Nat.le_add_right 5 5)=Fin.castAdd 5 i := rfl
      rw [C]
      simp [ix]
    have r : (fun i : Fin 5=>ix (i.natAdd 5))=(fun i=>(e i).2) := by
      funext i
      unfold ix
      rw [Fin.addCases_right]
    rw [l,r]
    change List.ofFn (Prod.fst ∘ e)++List.ofFn (Prod.snd ∘ e)=_
    rw [←List.map_ofFn,←List.map_ofFn,eL]
  have ip : (List.ofFn ix).Perm (List.finRange 10) := by
    rw [xlist]
    have H := pair_flatten_perm P
    rw [pflat] at H
    exact H.trans hPerm
  obtain ⟨q,hq,hi⟩ := permuted_list_index_inverse (List.ofFn ix) ip List.length_ofFn
  have ix' (i : Fin 10) : (List.ofFn ix).get (Fin.cast List.length_ofFn.symm i)=ix i := by simp only [List.get_eq_getElem,Fin.val_cast,List.getElem_ofFn]
  have hq' i : q (ix i)=i := by have E:=hq i;rwa [ix'] at E
  have hi' i : ix (q i)=i := by have E:=hi i;rwa [ix'] at E
  have inj i j (E : ix i=ix j) : i=j :=
    (hq' i).symm.trans ((congrArg q E).trans (hq' j))
  let x := fun t (i : Fin 5)=>X t (e i).1
  let y := fun t (i : Fin 5)=>X t (e i).2
  let A := fun i : Fin 5=>V (e i).1
  have Mem i : e i∈P := List.mem_iff_get.mpr ⟨_,rfl⟩
  have Vanti i j : V (e i).1 j= -V (e i).2 j := pa _ (Mem i) j
  have aort i j (ne : i≠j) : dot (A i) (A j)=0 := by
    have distinct : i.val≠j.val := fun E=>ne (Fin.ext E)
    have li : i.val<P.length := by rw [plen];exact i.isLt
    have lj : j.val<P.length := by rw [plen];exact j.isLt
    by_cases lt : i.val<j.val
    · exact po.rel_getElem_of_lt li lj lt
    · rw [AwgnFieldProjection.dot_comm]
      exact po.rel_getElem_of_lt lj li (by omega)
  have ap t i : dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1 :=
    ⟨hunit _ _,hunit _ _⟩
  have xp i : ix (Fin.castAdd 5 i)=(e i).1 := by simp [ix]
  have yp i : ix (Fin.natAdd 5 i)=(e i).2 := by unfold ix;rw [Fin.addCases_right]
  have cap' t i j (ne : i≠j) :
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K := by
    have l (E : (e i).1=(e j).1) : False := ne (Fin.ext (congrArg (fun a : Fin 10=>a.val)
      (inj _ _ ((xp i).trans (E.trans (xp j).symm)))))
    have r (E : (e i).2=(e j).2) : False := by
      have C := congrArg (fun a : Fin 10=>a.val) (inj _ _ ((yp i).trans (E.trans (yp j).symm)))
      change 5+i.val=5+j.val at C
      exact ne (Fin.ext (by omega))
    have m (i j : Fin 5) (E : (e i).1=(e j).2) : False := by
      have C := congrArg (fun a : Fin 10=>a.val) (inj _ _ ((xp i).trans (E.trans (yp j).symm)))
      change i.val=5+j.val at C
      have h := i.isLt
      omega
    exact ⟨cap _ _ _ l,cap _ _ _ (m i j),cap _ _ _ (fun E=>m j i E.symm),cap _ _ _ r⟩
  have hraw i j : RealConverges (fun t=>pairCenter (x t i) (y t i) j) 0 := by
    have G := limit_mul _ _ _ _ (limit_const ((1:R)/2)) (limit_add _ _ _ _ (hX (e i).1 j) (hX (e i).2 j))
    have E : ((1:R)/2)*(V (e i).1 j+V (e i).2 j)=0 := by rw [Vanti i j];grind
    rwa [E] at G
  have ha i j : RealConverges (fun t=>physicalAxis (x t) (y t) i j) (A i j) := by
    have G := limit_mul _ _ _ _ (limit_const ((1:R)/2)) (limit_sub _ _ _ _ (hX (e i).1 j) (hX (e i).2 j))
    have E : ((1:R)/2)*(V (e i).1 j-V (e i).2 j)=A i j := by
      have H := Vanti i j
      dsimp [A]
      grind
    rwa [E] at G
  have eq (t : Nat) : pairedSites (x t) (y t)=(fun i=>X t (ix i)) := by
    funext i
    refine Fin.addCases (motive:=fun i=>pairedSites (x t) (y t) i=X t (ix i))
      (fun i : Fin 5=>?_) (fun i : Fin 5=>?_) i
    · unfold pairedSites;rw [Fin.addCases_left,xp]
    · unfold pairedSites;rw [Fin.addCases_right,yp]
  intro ε he
  obtain ⟨N,H⟩ := physical_all_paired_orthonormal_limit x y T K hT ht hk ap cap'
    hraw A ha (fun i=>hu (e i).1) aort φ hφ0 hφ1 ε he
  refine ⟨N,fun t ht=>?_⟩
  have P := H t ht
  have E := ordered_energy_reindex (X t) φ (T t*T t) ix q hq' hi' id id (fun _=>rfl) (fun _=>rfl)
  rw [eq] at P
  change orderedTangentEnergy φ (T t*T t) (fun i=>X t (ix i))=orderedTangentEnergy φ (T t*T t) (X t) at E
  rwa [E] at P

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
