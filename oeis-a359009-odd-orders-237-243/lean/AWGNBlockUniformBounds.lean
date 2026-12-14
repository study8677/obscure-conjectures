import AWGNCentroidInputBound

namespace AwgnCompletion
open AwgnFieldProjection (OriginData IndexedRank countSites finSum dot codeGram CoordinateIndependent)
local notation "R" => RatCompletion

theorem uniform_finite_boxes {d : Nat} (p : R→Nat→Fin d→Prop)
    (mon : ∀ B C t i,B≤C→p B t i→p C t i)
    (h : ∀ i,∃ B:R,0<B ∧ ∃ N,∀ t,N≤t→p B t i) :
    ∃ B:R,0<B ∧ ∃ N,∀ t,N≤t→∀ i,p B t i := by
  induction d with
  | zero => exact ⟨1,by grind,0,fun _ _ i=>Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨B,hB,N,hN⟩ := h 0
    obtain ⟨C,hC,J,hJ⟩ := ih (fun B t i=>p B t i.succ)
      (fun B C t i=>mon B C t i.succ) (fun i=>h i.succ)
    refine ⟨B+C,by grind,N+J,fun t ht i=>?_⟩
    refine Fin.cases ?_ (fun j=>?_) i
    · exact mon B _ t 0 (by grind) (hN t (by omega))
    · exact mon C _ t j.succ (by grind) (hJ t (by omega) j)

theorem eventually_matrix_uniform_box {n d : Nat} (D : Nat→Fin n→Fin d→R) (D0 : Fin n→Fin d→R)
    (hD : ∀ i j,RealConverges (fun t=>D t i j) (D0 i j)) :
    ∃ B:R,0<B ∧ ∃ N,∀ t,N≤t→∀ i j,-B≤D t i j ∧ D t i j≤B := by
  have row i : ∃ B:R,0<B ∧ ∃ N,∀ t,N≤t→∀ j,-B≤D t i j ∧ D t i j≤B :=
    uniform_finite_boxes (fun B t j=> -B≤D t i j ∧ D t i j≤B)
      (fun B C t j hA hB=>by grind) (fun j=>eventual_bound _ _ (hD i j))
  exact uniform_finite_boxes (fun B t i=>∀ j,-B≤D t i j ∧ D t i j≤B)
    (fun B C t i H J j=>by have K:=J j;grind) row

theorem uniform_list_positive_floors {α : Type} (p : R→Nat→α→Prop) (L : List α)
    (mon : ∀ c c' t x,c≤c'→p c' t x→p c t x)
    (h : ∀ x∈L,∃ c:R,0<c ∧ ∃ N,∀ t,N≤t→p c t x) :
    ∃ c:R,0<c ∧ ∃ N,∀ t,N≤t→∀ x∈L,p c t x := by
  induction L with
  | nil => exact ⟨1,by grind,0,by simp⟩
  | cons a L ih =>
    obtain ⟨A,hA,N,hN⟩ := h a (by simp)
    obtain ⟨B,hB,J,hJ⟩ := ih (fun x hx=>h x (by simp [hx]))
    by_cases H : A≤B
    · refine ⟨A,hA,N+J,fun t ht x hx=>?_⟩
      rcases List.mem_cons.mp hx with eq | hm
      · subst x; exact hN t (by omega)
      · exact mon _ _ t x H (hJ t (by omega) x hm)
    · have H' : B≤A := by grind
      refine ⟨B,hB,N+J,fun t ht x hx=>?_⟩
      rcases List.mem_cons.mp hx with eq | hm
      · subst x; exact mon _ _ t a H' (hN t (by omega))
      · exact hJ t (by omega) x hm

theorem uniform_fin_positive_floors {n : Nat} (p : R→Nat→Fin n→Prop)
    (mon : ∀ c c' t x,c≤c'→p c' t x→p c t x)
    (h : ∀ x,∃ c:R,0<c ∧ ∃ N,∀ t,N≤t→p c t x) :
    ∃ c:R,0<c ∧ ∃ N,∀ t,N≤t→∀ x,p c t x := by
  obtain ⟨c,hc,N,hN⟩ := uniform_list_positive_floors p (List.finRange n) mon (fun x _=>h x)
  exact ⟨c,hc,N,fun t ht x=>hN t ht x (List.mem_finRange x)⟩

theorem centroid_weight_common_floor {m d : Nat} {V : Fin m→Fin d→R} {L}
    {O : OriginData V L} (C : IndexedRank V O)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (ho : L.Pairwise AwgnFieldProjection.orthogBlocks) :
    let W := fun t i=>X t (C.regularOrigins.orderedIx i)
    let Y := fun t i=>movingResidual W (fun t=>X t i) t
    ∃ c:R,0<c ∧ ∃ N,∀ t,N≤t→∀ B∈centroidBlocks C,∀ i,c≤B.weight Y t i := by
  intro W Y
  apply uniform_list_positive_floors (fun c t B=>∀ i,c≤B.weight Y t i) (centroidBlocks C)
  · exact fun c c' t B h hh i=>AwgnFieldToolkit.le_trans h (hh i)
  · intro B hB
    apply uniform_fin_positive_floors (fun c t i=>c≤B.weight Y t i)
    · exact fun c c' t i h hh=>AwgnFieldToolkit.le_trans h hh
    · intro i
      have P := ((centroid_block_limit_data C B hB).1 i).1
      have hh := (actual_centroid_limits C ho X hX B hB).1 i
      obtain ⟨N,H⟩ := hh (B.q i/2) (by grind)
      exact ⟨B.q i/2,by grind,N,fun t ht=>by have Q:=H t ht;grind⟩

theorem sum_over_list_nonnegative {a : Type} (f : a→R) (L : List a)
    (h : ∀ i∈L,0≤f i) : 0≤(L.map f).foldr (·+·) 0 := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have I := h i (by simp)
    have J := ih (fun i hi=>h i (by simp [hi]))
    simp only [List.map_cons,List.foldr_cons]
    grind

theorem sum_over_list_bounds_each {a : Type} (f : a→R) (L : List a)
    (h : ∀ i∈L,0≤f i) (i : a) (hi : i∈L) : f i≤(L.map f).foldr (·+·) 0 := by
  induction L with
  | nil => simp at hi
  | cons a L ih =>
    have I := h a (by simp)
    have H x (hx : x∈L) := h x (by simp [hx])
    simp only [List.map_cons,List.foldr_cons]
    rcases List.mem_cons.mp hi with eq|mem
    · subst i
      have P := sum_over_list_nonnegative f L H
      grind
    · have T := ih H mem
      grind

theorem limit_sum_over_fixed_list_zero {a : Type} (f : Nat→a→R) (L : List a)
    (h : ∀ i∈L,RealConverges (fun t=>f t i) 0) :
    RealConverges (fun t=> (L.map (f t)).foldr (·+·) 0) 0 := by
  induction L with
  | nil => exact limit_const 0
  | cons i L ih =>
    have J := ih (fun j hj=>h j (by simp [hj]))
    have H := limit_add _ _ _ _ (h i (by simp)) J
    have E : (0:R)+0=0 := by grind
    rwa [E] at H

theorem two_centroid_blocks_disjoint {m : Nat} (L : List (CentroidBlock m))
    (hn : (L.flatMap (fun B=>List.ofFn B.ix)).Nodup)
    (A B : CentroidBlock m) (hA : A∈L) (hB : B∈L) (hNe : A≠B)
    (i : Fin (A.n+1)) (j : Fin (B.n+1)) : A.ix i≠B.ix j := by
  induction L with
  | nil => simp at hA
  | cons E L ih =>
    rw [List.flatMap_cons] at hn
    obtain ⟨_,hNL,hD⟩ := List.nodup_append.mp hn
    rcases List.mem_cons.mp hA with a|a <;> rcases List.mem_cons.mp hB with b|b
    · exact False.elim (hNe (a.trans b.symm))
    · subst A
      exact hD _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _
        (List.mem_flatMap.mpr ⟨B,b,List.mem_ofFn.mpr ⟨j,rfl⟩⟩)
    · subst B
      exact Ne.symm (hD _ (List.mem_ofFn.mpr ⟨j,rfl⟩) _
        (List.mem_flatMap.mpr ⟨A,a,List.mem_ofFn.mpr ⟨i,rfl⟩⟩))
    · exact ih hNL a b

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
