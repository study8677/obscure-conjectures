import AWGNAllPairedCanonicalLimit
import AWGNCanonicalOrthonormalAxes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec finSum)

theorem fixed_orthogonal_map_energy {d m : Nat} (F : FixedOrthogonalMap d)
    (X : Fin m→Fin d→R) (φ : R→R) (s : R) :
    orderedTangentEnergy φ s (fun i=>F.run (X i))=orderedTangentEnergy φ s X := by
  unfold orderedTangentEnergy
  simp only [F.dot_preserve]

theorem fixed_orthogonal_map_paired_sites {d m : Nat} (F : FixedOrthogonalMap d)
    (x y : Fin m→Fin d→R) :
    pairedSites (fun i=>F.run (x i)) (fun i=>F.run (y i))=
      (fun i=>F.run (pairedSites x y i)) := by
  funext i
  refine Fin.addCases (motive:=fun i=>pairedSites (fun i=>F.run (x i)) (fun i=>F.run (y i)) i=
    F.run (pairedSites x y i)) (fun j : Fin m=>?_) (fun j : Fin m=>?_) i
  · unfold pairedSites
    rw [Fin.addCases_left,Fin.addCases_left]
  · unfold pairedSites
    rw [Fin.addCases_right,Fin.addCases_right]

theorem physical_all_paired_orthonormal_limit
    (x y : Nat→Fin 5→Fin (5+2)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (hraw : ∀ i j,RealConverges (fun t=>pairCenter (x t i) (y t i) j) 0)
    (A : Fin 5→Fin (5+2)→R)
    (ha : ∀ i j,RealConverges (fun t=>physicalAxis (x t) (y t) i j) (A i j))
    (hn : ∀ i,dot (A i) (A i)=1) (ho : ∀ i j,i≠j→dot (A i) (A j)=0)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      24-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  obtain ⟨F,axes⟩ := orthonormal_axes_can_be_canonical A hn ho
  let xs := fun t i=>F.run (x t i)
  let ys := fun t i=>F.run (y t i)
  have hs t i : dot (xs t i) (xs t i)=1 ∧ dot (ys t i) (ys t i)=1 := by
    simpa only [xs,ys,F.dot_preserve] using hu t i
  have cs t i j (ne : i≠j) :
      (T t*T t)*dot (xs t i) (xs t j)≤K ∧ (T t*T t)*dot (xs t i) (ys t j)≤K ∧
      (T t*T t)*dot (ys t i) (xs t j)≤K ∧ (T t*T t)*dot (ys t i) (ys t j)≤K := by
    simpa only [xs,ys,F.dot_preserve] using cap t i j ne
  have raw' i j : RealConverges (fun t=>pairCenter (xs t i) (ys t i) j) 0 := by
    have H := F.preserves_limits (fun t=>pairCenter (x t i) (y t i)) (fun _=>0) (hraw i) j
    rw [fixed_orthogonal_map_zero] at H
    simpa only [fixed_orthogonal_map_pair_center] using H
  have ax' i j : RealConverges (fun t=>physicalAxis (xs t) (ys t) i j) (basisVec (Fin.castAdd 2 i) j) := by
    have H := F.preserves_limits (fun t=>physicalAxis (x t) (y t) i) (A i) (ha i) j
    rw [axes i] at H
    simpa only [physicalAxis,fixed_orthogonal_map_pair_axis] using H
  intro ε he
  obtain ⟨N,H⟩ := physical_all_paired_canonical_limit xs ys T K hT ht hk hs cs raw' ax' φ hφ0 hφ1 ε he
  refine ⟨N,fun t ht=>?_⟩
  have P := H t ht
  have E := fixed_orthogonal_map_paired_sites F (x t) (y t)
  change 24-ε≤orderedTangentEnergy φ (T t*T t)
    (pairedSites (fun i=>F.run (x t i)) (fun i=>F.run (y t i))) at P
  rw [E,fixed_orthogonal_map_energy] at P
  exact P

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
