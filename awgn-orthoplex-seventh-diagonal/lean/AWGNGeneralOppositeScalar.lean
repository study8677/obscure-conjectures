import AWGNOppositeScalarSelection
import AWGNGeneralBoundedFourthDiagonal

namespace AwgnCompletion
local notation "R" => RatCompletion

theorem general_scalar_selection {k : Nat} (u : Fin (k+1)→R) (hk : 1≤k) :
    ∃ L : List (Fin (k+1)×Fin (k+1)), 2*L.length+k=k*k ∧ NoMixedOrientation L ∧
      (∀ e∈L,e.1≠e.2) ∧ 0≤(L.map (fun e=>u e.1*u e.2)).foldr (·+·) 0 := by
  let I := List.finRange (k+1)
  let v : PlanarAux.Point := ⟨1,0⟩
  have hI : 2≤I.length := by simp only [I,List.length_finRange]; omega
  obtain ⟨L,len,dup,ne,_,mass⟩ := PlanarAux.planar_halfplane_select
    (fun i=>⟨0,u i⟩) I (List.nodup_finRange _) hI v
      (by dsimp [v,PlanarAux.score]; grind)
      (fun i _=>by dsimp [v,PlanarAux.score]; grind)
  refine ⟨L,?_,dup,ne,?_⟩
  · simpa [I,List.length_finRange] using len
  · simpa [PlanarAux.planarListSum,PlanarAux.score,AwgnFieldToolkit.zero_mul,
      AwgnFieldToolkit.zero_add] using mass

theorem general_opposite_scalar_bounded_energy {m d k : Nat} (hk : 1≤k)
    (u : Fin (k+1)→R) (D : R) (hD : 0≤D) (F : Nat→(Fin (k+1)×Fin (k+1))→R)
    (x y : Nat→Fin m→Fin d→R) (s : Nat→R)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (f : Nat→(Fin (k+1)×Fin (k+1))→Fin m×Fin m) (r : Fin m→Fin (k+1))
    (ret : ∀ t e,r (f t e).1=e.1 ∧ r (f t e).2=e.2)
    (conv : ∀ e,e.1≠e.2→RealConverges (fun t=>F t e) (D*(u e.1*u e.2)))
    (lower : ∀ t e,e.1≠e.2→F t e≤s t*AwgnFieldProjection.dot
       (pairCenter (x t (f t e).1) (y t (f t e).1))
       (pairCenter (x t (f t e).2) (y t (f t e).2))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (s t) (pairedSites (x t) (y t)) := by
  obtain ⟨L,len,dup,ne,mass⟩ := general_scalar_selection u hk
  have CR := congrArg (fun a : Nat=>(a:R)) len
  rw [natr_add,natr_mul,natr_mul] at CR
  have Bcount : 4*((k:R)*(k:R)-(k:R))≤8*(L.length:R) := by grind
  have cv := limit_fixed_list_fold L F (fun e=>D*(u e.1*u e.2)) (fun e he=>conv e (ne e he))
  have mulFold (M : List (Fin (k+1)×Fin (k+1))) :
      (M.map (fun e=>D*(u e.1*u e.2))).foldr (·+·) 0 =
      D*(M.map (fun e=>u e.1*u e.2)).foldr (·+·) 0 := by
    induction M with
    | nil => simp [AwgnFieldToolkit.mul_zero]
    | cons e M ih =>
      simp only [List.map_cons,List.foldr_cons,ih]
      grind
  have scaledMass : 0≤(L.map (fun e=>D*(u e.1*u e.2))).foldr (·+·) 0 := by
    rw [mulFold]
    exact AwgnFieldToolkit.mul_nonneg hD mass
  intro ε he
  obtain ⟨N,H⟩ := cv (ε/8) (by grind)
  refine ⟨N,fun t ht=>?_⟩
  let G := fun e : Fin m×Fin m=>s t*AwgnFieldProjection.dot
       (pairCenter (x t e.1) (y t e.1)) (pairCenter (x t e.2) (y t e.2))
  have dne : ∀ e∈L.map (f t),e.1≠e.2 := by
    intro q hq
    obtain ⟨e,he,E⟩ := List.mem_map.mp hq
    subst q
    intro J
    exact ne e he ((ret t e).1.symm.trans ((congrArg r J).trans (ret t e).2))
  have bound := selected_centroid_edge_list_bound_paired_sites φ (s t) (x t) (y t) hφ0 hφ1
    (L.map (f t)) (no_mixed_orientation_edge_retraction L (f t) r (ret t) dup) dne
  change 8*((L.map (f t)).length:R)+8*((L.map (f t)).map G).foldr (·+·) 0≤_ at bound
  rw [List.length_map,List.map_map] at bound
  have mono : ∀ M : List (Fin (k+1)×Fin (k+1)), (∀ e∈M,e.1≠e.2)→
      (M.map (F t)).foldr (·+·) 0≤(M.map (G ∘ f t)).foldr (·+·) 0 := by
    intro M
    induction M with
    | nil => intro _; exact AwgnFieldToolkit.le_refl (a:=(0:R))
    | cons e M ih =>
      intro h
      have A := lower t e (h e List.mem_cons_self)
      have B := ih (fun q hq=>h q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons,List.foldr_cons,Function.comp_apply]
      grind
  have J := mono L ne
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
