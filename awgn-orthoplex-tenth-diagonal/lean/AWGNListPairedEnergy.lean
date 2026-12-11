import AWGNPackedPairSiteMass

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum)

theorem limit_fixed_list_fold {a : Type} (L : List a) (F : Nat→a→R) (u : a→R)
    (h : ∀ i∈L,RealConverges (fun n=>F n i) (u i)) :
    RealConverges (fun n=>(L.map (F n)).foldr (·+·) 0) ((L.map u).foldr (·+·) 0) := by
  induction L with
  | nil => exact limit_const 0
  | cons j L ih =>
    simp only [List.map_cons,List.foldr_cons]
    exact limit_add _ _ _ _ (h j List.mem_cons_self) (ih (fun i hi=>h i (List.mem_cons_of_mem _ hi)))

theorem no_mixed_orientation_lift {a b : Type} (L : List (a×a)) (i : a→b)
    (hi : ∀ x y,i x=i y→x=y) (h : NoMixedOrientation L) :
    NoMixedOrientation (L.map (fun e=>(i e.1,i e.2))) := by
  apply List.pairwise_map.mpr
  apply h.imp
  intro a b H
  constructor
  · intro E
    apply H.1
    exact Prod.ext (hi _ _ (congrArg Prod.fst E)) (hi _ _ (congrArg Prod.snd E))
  · intro E
    apply H.2
    exact Prod.ext (hi _ _ (congrArg Prod.fst E)) (hi _ _ (congrArg Prod.snd E))

theorem selected_centroid_edge_list_bound_paired_sites {m d : Nat} (φ : R→R) (s : R)
    (x y : Fin m→Fin d→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (L : List (Fin m×Fin m)) (hL : NoMixedOrientation L)
    (ne : ∀ e∈L,e.1≠e.2) :
    let c := fun i=>pairCenter (x i) (y i)
    8*(L.length:R)+8*(L.map (fun e=>s*dot (c e.1) (c e.2))).foldr (·+·) 0≤
       orderedTangentEnergy φ s (pairedSites x y) := by
  intro c
  let val : (Fin m×Fin m)→R := fun e=>if e.1=e.2 then 0 else pairCrossValue φ s x y e.1 e.2
  let U := List.ofFn (fun i : Fin m=>i)
  have mem (q : Fin m×Fin m) : q∈listCart U U := by
    apply List.mem_flatMap.mpr
    exact ⟨q.1,List.mem_ofFn.mpr ⟨q.1,rfl⟩,List.mem_map.mpr ⟨q.2,List.mem_ofFn.mpr ⟨q.2,rfl⟩,rfl⟩⟩
  have P := fold_nodup_subset_le (bothOrientations L) (listCart U U) val
    (both_orientations_nodup L hL ne) (fun {q} _=>mem q)
    (fun q _=>by unfold val; split
                 · exact AwgnFieldToolkit.le_refl
                 · exact pair_cross_value_nonnegative φ s x y hφ0 _ _)
  have sym (e : Fin m×Fin m) : val (swapPair e)=val e := by
    by_cases H : e.1=e.2
    · simp [val,swapPair,H]
    · simp [val,swapPair,H,Ne.symm H,pair_cross_value_symm φ s x y e.2 e.1]
  rw [both_orientations_sum L val sym] at P
  change _≤((listCart (List.ofFn _) (List.ofFn _)).map (fun a=>val (a.1,a.2))).foldr (·+·) 0 at P
  rw [cart_fin_sum (fun i : Fin m=>i) (fun j : Fin m=>j) (fun i j=>val (i,j))] at P
  have H := pair_cross_masked_le_sites φ s x y hφ0
  change finSum (fun i=>finSum (fun j=>val (i,j)))≤_ at H
  have lower (M : List (Fin m×Fin m)) (hM : ∀ e∈M,e.1≠e.2) :
      4*(M.length:R)+4*(M.map (fun e=>s*dot (c e.1) (c e.2))).foldr (·+·) 0≤
        (M.map val).foldr (·+·) 0 := by
    induction M with
    | nil =>
      change 4*(0:R)+4*0≤0
      grind
    | cons e M ih =>
      have J := ih (fun q hq=>hM q (List.mem_cons_of_mem _ hq))
      have K := pair_cross_value_lower φ s x y hφ1 e.1 e.2
      change 4+4*(s*dot (c e.1) (c e.2))≤_ at K
      have E : val e=pairCrossValue φ s x y e.1 e.2 := by simp [val,hM _ List.mem_cons_self]
      simp only [List.length_cons,List.map_cons,List.foldr_cons,E,natr_add]
      grind
  have Q := lower L ne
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
