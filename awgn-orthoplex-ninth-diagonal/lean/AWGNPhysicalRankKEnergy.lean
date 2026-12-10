import AWGNRankKEnergy

namespace AwgnCompletion
open AwgnFieldProjection (OriginData IndexedRank SingularSeed countSites orthogBlocks ConnectedUnitBlock
  CoordinateIndependent gathered coordinates finSum dot codeGram)
local notation "R" => RatCompletion

theorem list_get_map_index {a b : Type} (L : List a) (f : a→b) :
    List.ofFn (fun i : Fin L.length=>f (L.get i))=L.map f := by
  conv => rhs; rw [←List.ofFn_getElem (xs:=L),List.map_ofFn]
  rfl

theorem injective_ofFn_nodup {a : Type} {n : Nat} (ix : Fin n→a)
    (h : (List.ofFn ix).Nodup) : ∀ i j,ix i=ix j→i=j := by
  intro i j H
  let O := List.ofFn ix
  let i' : Fin O.length := ⟨i,by simp [O]⟩
  let j' : Fin O.length := ⟨j,by simp [O]⟩
  have H' : O.get i'=O.get j' := by
    simpa only [O,i',j',List.get_eq_getElem,List.getElem_ofFn] using H
  have E := AwgnFieldProjection.listGet_inj O h i' j' H'
  apply Fin.ext
  exact congrArg (fun z : Fin O.length=>z.val) E

theorem fin_sum_on_list {a : Type} (L : List a) (f : a→R) :
    finSum (fun i : Fin L.length=>f (L.get i))=(L.map f).foldr (·+·) 0 := by
  unfold finSum
  rw [list_get_map_index]

theorem physical_rank_k_ordered_energy {m d k : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (hL : countSites L=d+k) (hK : C.singularCount=k) (hk : 1<k)
    (ho : L.Pairwise orthogBlocks) (hu : ∀ i,dot (V i) (V i)=1)
    (hConn : ∀ b∈L,ConnectedUnitBlock b) (hn : O.flatten.Nodup)
    (hz : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (s : Nat→R) (Cmax : R) (hC : 0≤Cmax) (hs : ∀ t,0<s t)
    (hOff : ∀ t i j,i≠j→s t*dot (X t i) (X t j)≤Cmax)
    (φ : R→R) (hφ0 : ∀ u,0≤φ u) (hφ1 : ∀ u,1+u≤φ u) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤
      finSum (fun i=>finSum (fun j=>if i=j then 0 else φ (s t*dot (X t i) (X t j)))) := by
  classical
  obtain ⟨S,g,gl,N,hN⟩ := actual_first_branch_simplex_lift C hL hK (by omega) ho hu hConn X hX
  let T := singularTags C
  let n := T.length
  let tag : Fin n→Fin m × (Fin C.singularCount × R) := T.get
  let ix : Fin n→Fin m := fun i=>(tag i).1
  let lab : Fin n→Fin C.singularCount := fun i=>(tag i).2.1
  let q : Fin n→R := fun i=>(tag i).2.2
  let W := fun t i=>X t (C.regularOrigins.orderedIx i)
  let W0 := fun i=>V (C.regularOrigins.orderedIx i)
  let y := fun t i=>movingResidual W (fun t=>X t (ix i)) t
  let G0 := fun i j=>simplexLimitRow C j (ix i)
  have hW : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j) :=
    fun i=>hX (C.regularOrigins.orderedIx i)
  have hIW : CoordinateIndependent W0 := by
    rw [show W0=gathered C.regularBlocks from (funext C.regularOrigins.orderedIx_gathered).symm]
    exact (C.split_kept_independence ho).1
  have hSing : C.singularOrigins.flatten.Nodup :=
    AwgnFieldProjection.origin_flatten_nodup C.singularOrigins hu
      (fun b hb=>hConn b (C.singular_whole_subset hb)) (C.split_orthogonality ho).2.1
  have tagMem i : tag i∈T := List.mem_iff_get.mpr ⟨i,rfl⟩
  have tagOrig i : ix i∈C.singularOrigins.flatten := by
    rw [←tags_origins C]
    exact List.mem_map.mpr ⟨tag i,tagMem i,rfl⟩
  have hinj : ∀ i j,ix i=ix j→i=j := by
    apply injective_ofFn_nodup
    rw [show List.ofFn ix=T.map Prod.fst from list_get_map_index T Prod.fst,tags_origins]
    exact hSing
  have seedInj : ∀ i j,seedIx S i=seedIx S j→i=j :=
    injective_ofFn_nodup _ ((seedIx_perm S).symm.nodup hSing)
  have hReg : C.regularOrigins.flatten.Nodup := by
    have H := (C.origin_partition).nodup hn
    exact (List.nodup_append.mp (List.nodup_append.mp H).1).1
  have regInj : ∀ i j,C.regularOrigins.orderedIx i=C.regularOrigins.orderedIx j→i=j := by
    apply injective_ofFn_nodup
    rw [C.regularOrigins.orderedIx_list]
    exact hReg
  have regOrth i j : dot (W0 i) (V (ix j))=0 :=
    singular_original_orthogonal_regular C ho (ix j) (tagOrig j) i
  have regNe i j : C.regularOrigins.orderedIx i≠ix j := by
    intro H
    have J := regOrth i j
    change dot (V (C.regularOrigins.orderedIx i)) (V (ix j))=0 at J
    rw [H,hu] at J
    grind
  let globalG : Nat→Fin m→Fin C.singularCount→R := fun t a j=>
    if h : ∃ i,seedIx S i=a then g t (Classical.choose h) j else 0
  have eG t i j : globalG t (seedIx S i) j=g t i j := by
    unfold globalG
    let h : ∃ a,seedIx S a=seedIx S i := ⟨i,rfl⟩
    rw [dite_eq_left h]
    rw [seedInj _ i (Classical.choose_spec h)]
  let G := fun t i=>globalG t (ix i)
  have hG i j : RealConverges (fun t=>G t i j) (G0 i j) := by
    have H := (seedIx_perm S).symm.subset (tagOrig i)
    obtain ⟨a,ha⟩ := List.mem_ofFn.mp H
    change RealConverges (fun t=>globalG t (ix i) j) (simplexLimitRow C j (ix i))
    simp only [←ha,eG]
    exact gl a j
  have hKernel : ∃ J,∀ t,J≤t→∀ a j,finSum (fun i=>G t i a*y t i j)=0 := by
    refine ⟨N,fun t ht a j=>?_⟩
    let f : Fin m→R := fun i=>globalG t i a*movingResidual W (fun t=>X t i) t j
    have H1 : finSum (fun i=>G t i a*y t i j)=(C.singularOrigins.flatten.map f).foldr (·+·) 0 := by
      change finSum (fun i : Fin T.length=> (f ∘ Prod.fst) (T.get i))=_
      rw [fin_sum_on_list,←List.map_map,tags_origins]
    have H2 : ((List.ofFn (seedIx S)).map f).foldr (·+·) 0=0 := by
      rw [List.map_ofFn]
      change finSum (fun i=>globalG t (seedIx S i) a*movingResidual W (fun t=>X t (seedIx S i)) t j)=0
      simp only [eG]
      exact (hN t ht a).2 j
    rw [H1,←fold_perm f (seedIx_perm S)]
    exact H2
  have hError i j (_ : lab i≠lab j) : EventuallyAboveSmall
      (fun t=>s t*dot (X t (ix i)) (X t (ix j))-s t*dot (y t i) (y t j)) := by
    have hCross z a : RealConverges (fun t=>dot (W t a) (X t (ix z))) 0 := by
      rw [←regOrth a z]
      exact limit_dot _ _ _ _ (hW a) (hX (ix z))
    have H := moving_projection_error_vanishes W W0 (fun t=>X t (ix i)) (fun t=>X t (ix j))
      s Cmax hIW hW
      (fun i j h=>hz _ _ (fun e=>h (regInj _ _ e))) (hCross i) (hCross j) hC hs
      (fun t i j h=>hOff t _ _ (fun e=>h (regInj _ _ e)))
      (fun t a=>⟨hOff t _ _ (regNe a i),hOff t _ _ (regNe a j)⟩)
    have E : (fun t=>s t*(dot (X t (ix i)) (X t (ix j))-dot (y t i) (y t j)))=
      (fun t=>s t*dot (X t (ix i)) (X t (ix j))-s t*dot (y t i) (y t j)) := by funext t;grind
    rwa [E] at H
  have hM a : finSum (fun i=>mask (lab i) a (q i))=1 := by
    change finSum (fun i : Fin T.length=>mask ((T.get i).2.1) a ((T.get i).2.2))=1
    rw [fin_sum_on_list T (fun e=>mask e.2.1 a e.2.2)]
    exact tag_group_mass C a
  have weight i j (h : lab i≠lab j) :
    (C.singularCount:R)*(-(dot (G0 i) (G0 j)))=q i*q j := by
    have H := simplex_cross_weight_at_tags C hSing (tag i) (tag j) (tagMem i) (tagMem j) h
    have hNZ : (C.singularCount:R)≠0 := by
      rw [hK]
      have H : (0:R)<(k:R) := by
        change ofRat 0<ofRat (k:Rat)
        apply (rat_lt_iff 0 (k:Rat)).mpr
        exact_mod_cast (show 0<k by omega)
      grind
    have J : (1/(C.singularCount:R))*(C.singularCount:R)=1 :=
      AwgnFieldToolkit.div_mul_cancel hNZ
    change -dot (G0 i) (G0 j)=(1/(C.singularCount:R))*q i*q j at H
    rw [H]
    grind
  have Q := ordered_cross_rank_k_energy (r:=C.singularCount) (by omega) ix hinj lab q
    (fun i=>tags_positive_half C (tag i) (tagMem i)) hM s
    (fun t=>AwgnFieldToolkit.le_of_lt (hs t)) X y G G0 hG weight hKernel hError φ hφ0 hφ1
  rwa [hK] at Q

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
