import AWGNPlanarNonacuteUnnormalized
import AWGNMixedScaleNormalLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec)

theorem physical_five_has_finite_normalized_weight
    (x y : Nat→Fin 5→Fin (5+2)→R) (T : Nat→R) (K B : R)
    (w : Nat→Fin 5→R) (ω : Fin 5→R) (v : Fin 5→Fin (5+2)→R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hw : ∀ t i,0≤w t i ∧ w t i≤B)
    (hwL : ∀ i,RealConverges (fun t=>w t i) (ω i))
    (hmass : ∀ i,ω i+coordSize (v i)=1)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (hraw : ∀ i k,RealConverges (fun t=>pairCenter (x t i) (y t i) k) 0)
    (hv : ∀ i k,RealConverges (fun t=>w t i*scaledCenter (x t) (y t) (T t) i k) (v i k))
    (ha : ∀ j k,RealConverges (fun t=>physicalAxis (x t) (y t) j k) (basisVec (Fin.castAdd 2 j) k)) :
    ∃ i,0<ω i := by
  classical
  by_cases yes : ∃ i,0<ω i
  · exact yes
  · exfalso
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    have ω0 i : ω i=0 := by
      have L := limit_preserves_le _ _ _ _ (limit_const 0) (hwL i) ⟨0,fun t _=>(hw t i).1⟩
      by_cases P : 0<ω i
      · exact False.elim (yes ⟨i,P⟩)
      · grind
    have H := mixed_scale_rescaled_pair_normal x y T K w B hT ht hk hw hu cap v
      (fun j=>basisVec (Fin.castAdd 2 j)) hraw hv ha
    have V (i j : Fin 5) : v i (Fin.castAdd 2 j)=0 := by
      have J := H i j
      rwa [basis_dot] at J
    let z := fun i=>normalPoint (v i)
    have hpos i : 0<PlanarAux.score (z i) (z i) := by
      have m := hmass i
      rw [ω0 i,AwgnFieldToolkit.zero_add] at m
      have hi : (z i).x≠0 ∨ (z i).y≠0 := by
        by_cases p : (z i).x=0
        · right
          intro q
          have A : v i=fun _=>0 := by
            funext j
            refine Fin.addCases (fun k=>V i k) (fun k=>?_) j
            have Kk : k=0 ∨ k=1 := by omega
            rcases Kk with e|e <;> subst k
            · exact p
            · exact q
          rw [A] at m
          unfold coordSize at m
          simp [realAbs,AwgnFieldProjection.finSum_zero] at m <;> grind
        · exact Or.inl p
      unfold PlanarAux.score
      rcases hi with p|q
      · have A := PlanarAux.nonzero_square_positive _ p
        have B := PlanarAux.square_nonnegative (z i).y
        grind
      · have A := PlanarAux.square_nonnegative (z i).x
        have B := PlanarAux.nonzero_square_positive _ q
        grind
    have hc t i j (ne : i≠j) : dot (X t i) (X t j)≤K := by
      obtain ⟨A,B,C,D⟩ := cap t i j ne
      have F := (physical_pair_sharp_box (x t) (y t) (T t) K A B C D).1
      change 0≤K-dot (X t i) (X t j) at F
      grind
    have cross i j (ne : i≠j) : PlanarAux.score (z i) (z j)≤0 := by
      change PlanarAux.score (normalPoint (v i)) (normalPoint (v j))≤0
      rw [←normal_point_score (V i)]
      have P := limit_mul _ _ _ _ (hwL i) (hwL j)
      rw [ω0 i,AwgnFieldToolkit.zero_mul] at P
      exact mixed_scale_cross_limit_nonpositive X w v K (fun t i=>(hw t i).1) hc hv ne P
    exact PlanarAux.no_five_unnormalized_nonacute z hpos cross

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
