import AWGNGeneralThreeHeavyDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)

theorem general_macro_edges_lower {d m b k : Nat} (hb : 0<b)
    (x y : Nat→Fin m→Fin d→R) (T : Nat→R)
    (source : Fin k→Fin b→Fin m) (ret : Fin m→Fin k)
    (rt : ∀ i r,ret (source i r)=i) (w : Nat→Fin k→Fin b→R)
    (h0 : ∀ t i r,0≤w t i r) (hm : ∀ t i,finSum (w t i)=1)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    let C := fun t i=>coordinates (fun r=>X t (source i r)) (w t i)
    (∀ i j,i≠j→RealConverges (fun t=>dot (C t i) (C t j)) 0)→
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  intro X C hh
  classical
  have pick (t : Nat) (e : Fin k×Fin k) : ∃ q : Fin b×Fin b,
      dot (C t e.1) (C t e.2)≤dot (X t (source e.1 q.1)) (X t (source e.2 q.2)) := by
    obtain ⟨i,j,H⟩ := weighted_centroid_dot_has_pair (fun r=>X t (source e.1 r))
      (fun r=>X t (source e.2 r)) (w t e.1) (w t e.2)
      hb hb (h0 t _) (h0 t _) (hm t _) (hm t _)
    exact ⟨(i,j),H⟩
  let h := fun t (e : Fin k×Fin k) =>
    (source e.1 (Classical.choose (pick t e)).1,source e.2 (Classical.choose (pick t e)).2)
  let I := List.finRange k
  let L := withinList I
  have dup := within_oriented_unique I (List.nodup_finRange k)
  have ne e (em : e∈L) : e.1≠e.2 :=
    (within_pair_mem I e em).2.2 (List.nodup_finRange k)
  have count : 2*L.length+k=k*k := by simpa [I,L] using within_list_count I
  have CR := congrArg (fun a : Nat=>(a:R)) count
  rw [natr_add,natr_mul,natr_mul] at CR
  have B : 4*((k:R)*(k:R)-(k:R))≤8*(L.length:R) := by grind
  let F := fun t (e : Fin k×Fin k)=>dot (C t e.1) (C t e.2)
  have LL := limit_fixed_list_fold L F (fun _=>0) (fun e em=>hh e.1 e.2 (ne e em))
  have ZF : (L.map (fun _=>(0:R))).foldr (·+·) 0=0 := by
    suffices ∀ M : List (Fin k×Fin k),(M.map (fun _=>(0:R))).foldr (·+·) 0=0 from this L
    intro M
    induction M <;> simp [*,AwgnFieldToolkit.zero_add]
  rw [ZF] at LL
  intro ε he
  obtain ⟨N,H⟩ := LL (ε/8) (by grind)
  refine ⟨N,fun t ht=>?_⟩
  let G := fun e : Fin m×Fin m=>dot (X t e.1) (X t e.2)
  have st e : ret (h t e).1=e.1 ∧ ret (h t e).2=e.2 := ⟨rt _ _,rt _ _⟩
  have hd := no_mixed_orientation_edge_retraction L (h t) ret st dup
  have hn e (em : e∈L.map (h t)) : e.1≠e.2 := by
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp em
    intro E
    exact ne u um ((st u).1.symm.trans ((congrArg ret E).trans (st u).2))
  have EE := selected_centroid_edge_list_bound_paired_sites φ (T t*T t) (x t) (y t) hφ0 hφ1 _ hd hn
  have E : G=(fun e=>(T t*T t)*dot (pairCenter (x t e.1) (y t e.1))
    (pairCenter (x t e.2) (y t e.2))) := funext (fun e=>scale_center_dot (x t) (y t) (T t) e.1 e.2)
  dsimp only at EE
  rw [←E,List.length_map,List.map_map] at EE
  have A := le_fold_scores_by_terms L (F t) (G ∘ h t) 0
    (fun e _=>by have P := Classical.choose_spec (pick t e); dsimp [F,G,h]; grind)
  have P := (H t ht).2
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
