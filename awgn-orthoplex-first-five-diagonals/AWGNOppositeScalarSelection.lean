import AWGNHalfPlaneFourSelector
import AWGNListPairedEnergy
import AWGNMixedScaleNormalLimits

namespace AwgnCompletion
local notation "R" => RatCompletion

/-- Choosing actual representatives separately for each edge preserves uniqueness
    provided the endpoints retract to the original endpoints. -/
theorem no_mixed_orientation_edge_retraction {a b : Type} (L : List (a×a))
    (f : a×a→b×b) (r : b→a)
    (h : ∀ e, r (f e).1=e.1 ∧ r (f e).2=e.2)
    (dup : NoMixedOrientation L) : NoMixedOrientation (L.map f) := by
  apply List.pairwise_map.mpr
  apply dup.imp
  intro e q N
  have X := h e
  have Y := h q
  constructor
  · intro E
    apply N.1
    apply Prod.ext
    · calc e.1 = r (f e).1 := X.1.symm
           _ = r (f q).1 := congrArg (fun u : b×b=>r u.1) E
           _ = q.1 := Y.1
    · calc e.2 = r (f e).2 := X.2.symm
           _ = r (f q).2 := congrArg (fun u : b×b=>r u.2) E
           _ = q.2 := Y.2
  · intro E
    apply N.2
    apply Prod.ext
    · calc e.1 = r (f e).1 := X.1.symm
           _ = r (f q).2 := congrArg (fun u : b×b=>r u.1) E
           _ = q.2 := Y.2
    · calc e.2 = r (f e).2 := X.2.symm
           _ = r (f q).1 := congrArg (fun u : b×b=>r u.2) E
           _ = q.1 := Y.1

theorem four_scalar_selection (u : Fin 4→R) :
    ∃ L : List (Fin 4×Fin 4), L.length=3 ∧ NoMixedOrientation L ∧
      (∀ e∈L,e.1≠e.2) ∧
      0≤(L.map (fun e=>u e.1*u e.2)).foldr (·+·) 0 := by
  obtain ⟨L,len,dup,ne,mass⟩ := PlanarAux.halfplane_four_selector
    (fun i=>⟨0,u i⟩) (fun _=>AwgnFieldToolkit.le_refl)
  refine ⟨L,len,dup,ne,?_⟩
  simpa [PlanarAux.score,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] using mass

theorem opposite_scalar_bounded_energy {m d : Nat}
    (u : Fin 4→R) (D : R) (hD : 0≤D) (F : Nat→(Fin 4×Fin 4)→R)
    (x y : Nat→Fin m→Fin d→R) (s : Nat→R)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (f : Nat→(Fin 4×Fin 4)→Fin m×Fin m) (r : Fin m→Fin 4)
    (ret : ∀ t e,r (f t e).1=e.1 ∧ r (f t e).2=e.2)
    (conv : ∀ e,e.1≠e.2→RealConverges (fun t=>F t e) (D*(u e.1*u e.2)))
    (lower : ∀ t e,e.1≠e.2→F t e≤s t*AwgnFieldProjection.dot
       (pairCenter (x t (f t e).1) (y t (f t e).1))
       (pairCenter (x t (f t e).2) (y t (f t e).2))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→24-ε≤orderedTangentEnergy φ (s t) (pairedSites (x t) (y t)) := by
  obtain ⟨L,len,dup,ne,mass⟩ := four_scalar_selection u
  have cv := limit_fixed_list_fold L F (fun e=>D*(u e.1*u e.2)) (fun e he=>conv e (ne e he))
  have mulFold (M : List (Fin 4×Fin 4)) :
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
  rw [List.length_map,len,List.map_map] at bound
  have mono : ∀ M : List (Fin 4×Fin 4), (∀ e∈M,e.1≠e.2)→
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

theorem opposite_scalar_divergent_products {m : Nat}
    (ζ : Nat→R) (z : Nat→Fin m→R) (v : Fin m→R) (K : R)
    (conv : ∀ i,RealConverges (fun t=>z t i) (v i))
    (cap : ∀ t i,ζ t*z t i≤K)
    (divg : (DivergesPositively ζ ∧ ∀ t,0<ζ t) ∨
             (DivergesPositively (fun t=> -ζ t) ∧ ∀ t,0< -ζ t)) :
    ∀ i j,0≤v i*v j := by
  intro i j
  rcases divg with ⟨h,p⟩|⟨h,p⟩
  · have V k := limit_nonpositive_of_diverging_scale_cap _ _ _ K (conv k) h p (fun t=>cap t k)
    have G := AwgnFieldToolkit.mul_nonneg (show 0≤-v i by have H:=V i;grind)
      (show 0≤-v j by have H:=V j;grind)
    grind
  · have V k := limit_nonpositive_of_diverging_scale_cap _ _ _ K (limit_neg _ _ (conv k)) h p
        (fun t=>by have P:=cap t k;grind)
    exact AwgnFieldToolkit.mul_nonneg (show 0≤v i by have H:=V i;grind)
      (show 0≤v j by have H:=V j;grind)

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
