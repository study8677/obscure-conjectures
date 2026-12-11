import AWGNGeneralFourRayDispatch
import AWGNGeneralTwoRayDispatch
import AWGNGeneralPhysicalOneRay

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec)

theorem general_physical_any_heavy_prefix_from_limits {m : Nat} (hm : 5≤m)
    (x y : Nat→Fin m→Fin (m+2)→R) (T : Nat→R) (K B : R)
    (w : Nat→Fin m→R) (ω : Fin m→R)
    (k : Nat) (hk4 : k≤4)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hw : ∀ t i,0<w t i ∧ w t i≤B)
    (hwL : ∀ i,RealConverges (fun t=>w t i) (ω i))
    (hh : ∀ i : Fin m,i.val<k→ω i=0)
    (hfin : ∀ t i,k≤i.val→w t i=1)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (v : Fin m→Fin (m+2)→R)
    (hraw : ∀ i k,RealConverges (fun t=>pairCenter (x t i) (y t i) k) 0)
    (hv : ∀ i k,RealConverges (fun t=>w t i*scaledCenter (x t) (y t) (T t) i k) (v i k))
    (ha : ∀ j k,RealConverges (fun t=>physicalAxis (x t) (y t) j k) (basisVec (Fin.castAdd 2 j) k))
    (hnz : ∀ i : Fin m,i.val<k→∃ j,v i j≠0)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((m-2:Nat):R)*((m-2:Nat):R)-((m-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases cases with H|H|H|H|H <;> subst k
  · obtain ⟨l,rfl⟩ : ∃ l,m=l+2 := ⟨m-2,by omega⟩
    have Ksub : l+2-2=l := by omega
    rw [Ksub]
    have L i j : RealConverges (fun t=>T t*pairCenter (x t i) (y t i) j) (v i j) := by
      have F := hv i j
      have E : (fun t=>w t i*scaledCenter (x t) (y t) (T t) i j)=(fun t=>T t*pairCenter (x t i) (y t i) j) := by
        funext t
        rw [hfin t i (by omega)]
        unfold scaledCenter
        grind
      rwa [E] at F
    exact general_fourth_convergent_scaled_midpoints (by omega) x y T K hT ht
      (fun t i=>((hu t i).1).trans (hu t i).2.symm) cap v L ha φ hφ0 hφ1
  · obtain ⟨l,rfl⟩ : ∃ l,m=l+2 := ⟨m-2,by omega⟩
    have Ksub : l+2-2=l := by omega
    rw [Ksub]
    have H := mixed_scale_rescaled_pair_normal x y T K w B hT ht hk
      (fun t i=>⟨AwgnFieldToolkit.le_of_lt (hw t i).1,(hw t i).2⟩)
      hu cap v (fun j=>basisVec (Fin.castAdd 2 j)) hraw hv ha
    have head j : v 0 (Fin.castAdd 2 j)=0 := by have P:=H 0 j;rwa [basis_dot] at P
    have pos : 0<PlanarAux.score (fourthNormalPoint (v 0)) (fourthNormalPoint (v 0)) := by
      rw [←fourth_normal_point_score head]
      have D := AwgnFieldProjection.dot_self_nonneg (v 0)
      by_cases E : dot (v 0) (v 0)=0
      · obtain ⟨j,hj⟩ := hnz 0 (by simp)
        exact False.elim (hj (AwgnFieldProjection.dot_self_eq_zero _ E j))
      · grind
    exact general_physical_one_ray_halfplane_lower (by omega) x y T K B w hT ht hk
      (fun t i=>⟨AwgnFieldToolkit.le_of_lt (hw t i).1,(hw t i).2⟩)
      (by have H:=hwL 0;rwa [hh 0 (by simp)] at H)
      (fun t j=>hfin t j.succ (by change 1≤j.val+1;omega)) hu cap v hraw hv ha pos φ hφ0 hφ1
  · obtain ⟨l,rfl⟩ : ∃ l,m=2+l := ⟨m-2,by omega⟩
    have Ksub : 2+l-2=l := by omega
    rw [Ksub]
    exact general_physical_two_rays_from_rescaled_limits (by omega) x y T K B w ω hT ht hk hw hwL
      (fun i=>hh _ i.isLt) (fun t r=>hfin t _ (by change 2≤2+r.val;omega))
      hu cap v hraw hv ha (fun i=>hnz _ i.isLt) φ hφ0 hφ1
  · obtain ⟨l,rfl⟩ : ∃ l,m=3+l := ⟨m-3,by omega⟩
    have Ksub : 3+l-2=l+1 := by omega
    rw [Ksub]
    exact general_physical_three_heavy_prefix_from_limits x y T K B w ω hT ht hk hw hwL
      (fun i=>hh _ i.isLt) (fun t r=>hfin t _ (by change 3≤3+r.val;omega))
      hu cap v hraw hv ha (fun i=>hnz _ i.isLt) φ hφ0 hφ1
  · obtain ⟨l,rfl⟩ : ∃ l,m=4+l := ⟨m-4,by omega⟩
    have Ksub : 4+l-2=l+2 := by omega
    rw [Ksub]
    exact general_physical_four_heavy_prefix_from_limits x y T K B w ω hT ht hk hw hwL hh
      (fun t r=>hfin t _ (by change 4≤4+r.val;omega)) hu cap v hraw hv ha hnz φ hφ0 hφ1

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
