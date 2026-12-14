import AWGNBlockUniformBounds
import AWGNOrientedPairUniqueness
import AWGNPhysicalRankKEnergy

namespace AwgnCompletion
open AwgnFieldProjection (OriginData IndexedRank finSum)
local notation "R" => RatCompletion

def swapPair {a : Type} (e : a×a) : a×a := (e.2,e.1)

theorem no_mixed_orientation_no_reverse {a : Type} (L : List (a×a))
    (h : NoMixedOrientation L) (hd : ∀ e∈L,e.1≠e.2) :
    ∀ e∈L,∀ f∈L,e≠swapPair f := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨H,T⟩ := List.pairwise_cons.mp h
    intro e he f hf E
    rcases List.mem_cons.mp he with he|he <;> rcases List.mem_cons.mp hf with hf|hf
    · rw [he,hf] at E
      exact hd a List.mem_cons_self (congrArg Prod.fst E)
    · rw [he] at E
      exact (H f hf).2 E
    · rw [hf] at E
      have F : a=swapPair e := by rw [E];rfl
      exact (H e he).2 F
    · exact ih T (fun e h=>hd e (List.mem_cons_of_mem _ h)) e he f hf E

def bothOrientations {a : Type} (L : List (a×a)) : List (a×a) := L++L.map swapPair

theorem both_orientations_nodup {a : Type} (L : List (a×a))
    (h : NoMixedOrientation L) (hd : ∀ e∈L,e.1≠e.2) :
    (bothOrientations L).Nodup := by
  unfold bothOrientations
  have hN : L.Nodup := h.imp (fun H=>H.1)
  have hM : (L.map swapPair).Nodup := by
    apply List.pairwise_map.mpr
    apply hN.imp
    intro a b H E
    apply H
    exact congrArg swapPair E
  apply List.nodup_append.mpr
  refine ⟨hN,hM,fun e he f hf=>?_⟩
  obtain ⟨w,hw,E⟩ := List.mem_map.mp hf
  rw [←E]
  exact no_mixed_orientation_no_reverse L h hd e he w hw

theorem both_orientations_mem_property {a : Type} (L : List (a×a)) (p : (a×a)→Prop)
    (h : ∀ e∈L,p e) (hs : ∀ e,p e→p (swapPair e)) :
    ∀ e∈bothOrientations L,p e := by
  intro e he
  rcases List.mem_append.mp he with E|E
  · exact h e E
  · obtain ⟨x,hx,H⟩ := List.mem_map.mp E
    rw [←H]
    exact hs x (h x hx)

theorem both_orientations_sum {a : Type} (L : List (a×a)) (f : (a×a)→R)
    (sym : ∀ e,f (swapPair e)=f e) :
    ((bothOrientations L).map f).foldr (·+·) 0=2*(L.map f).foldr (·+·) 0 := by
  unfold bothOrientations
  rw [List.map_append,fold_add_append_real,List.map_map]
  have E : f ∘ swapPair=f := funext sym
  rw [E]
  grind

theorem centroid_block_own_indices_nodup {m : Nat} (L : List (CentroidBlock m))
    (hn : (L.flatMap (fun B=>List.ofFn B.ix)).Nodup) (B : CentroidBlock m) (hB : B∈L) :
    (List.ofFn B.ix).Nodup := by
  induction L with
  | nil => simp at hB
  | cons A L ih =>
    rw [List.flatMap_cons] at hn
    obtain ⟨hA,hL,_⟩ := List.nodup_append.mp hn
    rcases List.mem_cons.mp hB with eq|hb
    · rwa [eq]
    · exact ih hL hb

def sitePairs {m : Nat} (B C : CentroidBlock m) : List (Fin m×Fin m) :=
  listCart (List.ofFn B.ix) (List.ofFn C.ix)

def expandedSitePairs {m : Nat} (L : List (CentroidBlock m×CentroidBlock m)) :
    List (Fin m×Fin m) := L.flatMap (fun e=>sitePairs e.1 e.2)

theorem two_blocks_common_site_same {m : Nat} (L : List (CentroidBlock m))
    (hn : (L.flatMap (fun B=>List.ofFn B.ix)).Nodup)
    (A B : CentroidBlock m) (hA : A∈L) (hB : B∈L)
    (i : Fin (A.n+1)) (j : Fin (B.n+1)) (E : A.ix i=B.ix j) : A=B := by
  by_cases H : A=B
  · exact H
  · exact False.elim (two_centroid_blocks_disjoint L hn A B hA hB H i j E)

theorem expanded_site_pairs_nodup {m : Nat} (blocks : List (CentroidBlock m))
    (hn : (blocks.flatMap (fun B=>List.ofFn B.ix)).Nodup)
    (L : List (CentroidBlock m×CentroidBlock m)) (hN : L.Nodup)
    (hL : ∀ e∈L,e.1∈blocks ∧ e.2∈blocks ∧ e.1≠e.2) :
    (expandedSitePairs L).Nodup := by
  induction L with
  | nil => simp [expandedSitePairs]
  | cons a L ih =>
    obtain ⟨hNa,hNT⟩ := List.nodup_cons.mp hN
    obtain ⟨hA,hB,hAB⟩ := hL a List.mem_cons_self
    let Local := sitePairs a.1 a.2
    have localN : Local.Nodup := by
      have H := cart_oriented_unique (List.ofFn a.1.ix) (List.ofFn a.2.ix)
        (centroid_block_own_indices_nodup blocks hn a.1 hA)
        (centroid_block_own_indices_nodup blocks hn a.2 hB)
        (fun x hx y hy=>by
          obtain ⟨i,hi⟩ := List.mem_ofFn.mp hx
          obtain ⟨j,hj⟩ := List.mem_ofFn.mp hy
          rw [←hi,←hj]
          exact two_centroid_blocks_disjoint blocks hn a.1 a.2 hA hB hAB i j)
      exact H.imp (fun H=>H.1)
    change (Local++expandedSitePairs L).Nodup
    apply List.nodup_append.mpr
    refine ⟨localN, ih hNT (fun e h=>hL e (List.mem_cons_of_mem _ h)),fun i hi j hj E=>?_⟩
    obtain ⟨b,hb,hj⟩ := List.mem_flatMap.mp hj
    obtain ⟨hC,hD,_⟩ := hL b (List.mem_cons_of_mem _ hb)
    obtain ⟨i1,i2⟩ := cart_pair_mem _ _ i hi
    obtain ⟨j1,j2⟩ := cart_pair_mem _ _ j hj
    obtain ⟨i1,hi1⟩ := List.mem_ofFn.mp i1
    obtain ⟨i2,hi2⟩ := List.mem_ofFn.mp i2
    obtain ⟨j1,hj1⟩ := List.mem_ofFn.mp j1
    obtain ⟨j2,hj2⟩ := List.mem_ofFn.mp j2
    have E1 : a.1=b.1 := two_blocks_common_site_same blocks hn a.1 b.1 hA hC i1 j1
      (hi1.trans ((congrArg Prod.fst E).trans hj1.symm))
    have E2 : a.2=b.2 := two_blocks_common_site_same blocks hn a.2 b.2 hB hD i2 j2
      (hi2.trans ((congrArg Prod.snd E).trans hj2.symm))
    exact hNa ((Prod.ext E1 E2).symm ▸ hb)

theorem expanded_site_pair_distinct {m : Nat} (blocks : List (CentroidBlock m))
    (hn : (blocks.flatMap (fun B=>List.ofFn B.ix)).Nodup)
    (L : List (CentroidBlock m×CentroidBlock m))
    (hL : ∀ e∈L,e.1∈blocks ∧ e.2∈blocks ∧ e.1≠e.2)
    (f : Fin m×Fin m) (hf : f∈expandedSitePairs L) : f.1≠f.2 := by
  obtain ⟨e,he,hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨hA,hB,hAB⟩ := hL e he
  obtain ⟨hi,hj⟩ := cart_pair_mem _ _ f hf
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hi
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hj
  rw [←hi,←hj]
  exact two_centroid_blocks_disjoint blocks hn _ _ hA hB hAB i j

theorem fold_nodup_subset_le {a : Type} [DecidableEq a] (l m : List a) (f : a→R)
    (hn : l.Nodup) (hi : l⊆m) (h : ∀ e∈m,0≤f e) :
    (l.map f).foldr (·+·) 0≤(m.map f).foldr (·+·) 0 := by
  induction l generalizing m with
  | nil =>
    exact sum_over_list_nonnegative f m h
  | cons a L ih =>
    obtain ⟨h0,hN⟩ := List.nodup_cons.mp hn
    have hm : a∈m := hi List.mem_cons_self
    have HE := fold_perm f (List.perm_cons_erase hm)
    have hT : L⊆m.erase a := by
      intro b hb
      have N : b≠a := fun e=>h0 (e ▸ hb)
      exact (List.mem_erase_of_ne N).mpr (hi (List.mem_cons_of_mem _ hb))
    have H := ih (m.erase a) hN hT (fun b hb=>h b (List.erase_subset hb))
    rw [HE]
    simp only [List.map_cons,List.foldr_cons]
    grind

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
