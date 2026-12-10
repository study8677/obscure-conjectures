import AWGNMixedScaleNormalLimits
import AWGNPlanarPolarBranches
import AWGNGeneralPhysicalOppositeDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec)

theorem general_physical_two_independent_add_left {k : Nat}
    (x y : Nat→Fin (2+k)→Fin ((2+k)+2)→R) (T : Nat→R) (K B : R)
    (w : Nat→Fin (2+k)→R) (w0 : Fin (2+k)→R)
    (hT : DivergesPositively T) (hT0 : ∀ n,0<T n) (hK : 0≤K)
    (hw : ∀ t i,0≤w t i ∧ w t i≤B)
    (hwL : ∀ i,RealConverges (fun t=>w t i) (w0 i))
    (z₀ : w0 (generalOppositeAnchor 0)=0) (z₁ : w0 (generalOppositeAnchor 1)=0)
    (hw₁ : ∀ t (i : Fin k),w t (generalOppositeResidual i)=1)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (v : Fin (2+k)→Fin ((2+k)+2)→R)
    (hraw : ∀ i k,RealConverges (fun t=>pairCenter (x t i) (y t i) k) 0)
    (hv : ∀ i k,RealConverges (fun t=>w t i*scaledCenter (x t) (y t) (T t) i k) (v i k))
    (ha : ∀ j k,RealConverges (fun t=>physicalAxis (x t) (y t) j k) (basisVec (Fin.castAdd 2 j) k))
    (hdet : PlanarAux.perp (arbitraryOppositePoint (v (generalOppositeAnchor 0))) (arbitraryOppositePoint (v (generalOppositeAnchor 1)))≠0)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  let X := fun t=>scaledCenter (x t) (y t) (T t)
  have H := mixed_scale_rescaled_pair_normal x y T K w B hT hT0 hK hw hu cap v
    (fun j=>basisVec (Fin.castAdd 2 j)) hraw hv ha
  have V (i j : Fin (2+k)) : v i (Fin.castAdd 2 j)=0 := by
    have G := H i j
    rwa [basis_dot] at G
  have hc t i j (ne : i≠j) : dot (X t i) (X t j)≤K := by
    obtain ⟨A,B,C,D⟩ := cap t i j ne
    have F := (physical_pair_sharp_box (x t) (y t) (T t) K A B C D).1
    change 0≤K-dot (X t i) (X t j) at F
    grind
  have cross (i j : Fin (2+k)) (ne : i≠j) (z : w0 i=0) :
      PlanarAux.score (arbitraryOppositePoint (v i)) (arbitraryOppositePoint (v j))≤0 := by
    rw [←arbitrary_opposite_point_score (V i)]
    have P := limit_mul _ _ _ _ (hwL i) (hwL j)
    rw [z,AwgnFieldToolkit.zero_mul] at P
    exact mixed_scale_cross_limit_nonpositive X w v K (fun t i=>(hw t i).1) hc hv ne P
  have aa := cross (generalOppositeAnchor 0) (generalOppositeAnchor 1) (by
    intro E
    have E' := congrArg Fin.val E
    change 0=1 at E'
    omega) z₀
  let f : Fin k→Fin (2+k) := fun i=>generalOppositeResidual i
  have p i : PlanarAux.score (arbitraryOppositePoint (v (generalOppositeAnchor 0))) (arbitraryOppositePoint (v (f i)))≤0 := by
    apply cross (generalOppositeAnchor 0) (f i) _ z₀
    intro E
    have C := congrArg Fin.val E
    simp [f,generalOppositeResidual,generalOppositeAnchor] at C <;> omega
  have q i : PlanarAux.score (arbitraryOppositePoint (v (generalOppositeAnchor 1))) (arbitraryOppositePoint (v (f i)))≤0 := by
    apply cross (generalOppositeAnchor 1) (f i) _ z₁
    intro E
    have C := congrArg Fin.val E
    simp [f,generalOppositeResidual,generalOppositeAnchor] at C <;> omega
  have A (i j : Fin k) : 0≤dot (v (f i)) (v (f j)) := by
    rw [arbitrary_opposite_point_score (V (f i))]
    exact PlanarAux.planar_nonacute_rays_acute_polar _ _ _ _ aa hdet (p i) (q i) (p j) (q j)
  have cover i j : RealConverges (fun t=>X t (f i) j) (v (f i) j) := by
    have G := hv (f i) j
    have E : (fun t=>w t (f i)*X t (f i) j) = fun t=>X t (f i) j := by
      funext t
      dsimp [f]
      rw [hw₁]
      grind
    rwa [E] at G
  let I := List.finRange k
  let L := withinList I
  let M := L.map (fun (e : Fin k×Fin k)=>(f e.1,f e.2))
  have inj (i j : Fin k) (E : f i=f j) : i=j := by
    have Q := congrArg Fin.val E
    dsimp [f,generalOppositeResidual] at Q
    apply Fin.ext
    omega
  have hM : NoMixedOrientation M :=
    no_mixed_orientation_lift L f inj (within_oriented_unique I (List.nodup_finRange k))
  have hneM e (he : e∈M) : e.1≠e.2 := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    exact fun E=>(within_pair_mem I r hr).2.2 (List.nodup_finRange k) (inj _ _ E)
  have cnt : 2*M.length+k=k*k := by
    have E := within_list_count I
    simpa [M,L,I] using E
  have CR := congrArg (fun a : Nat=>(a:R)) cnt
  rw [natr_add,natr_mul,natr_mul] at CR
  have B : 4*((k:R)*(k:R)-(k:R))≤8*(M.length:R) := by grind
  have S : 0≤(M.map (fun e=>dot (v e.1) (v e.2))).foldr (·+·) 0 :=
    PlanarAux.planar_fold_nonneg M _ (fun e em=>by
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp em
      exact A r.1 r.2)
  have LL := limit_fixed_list_fold M (fun t e=>dot (X t e.1) (X t e.2))
    (fun e=>dot (v e.1) (v e.2)) (fun e em=>by
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp em
      exact limit_dot _ _ _ _ (cover r.1) (cover r.2))
  intro ε hε
  obtain ⟨N,HN⟩ := LL (ε/8) (by grind)
  refine ⟨N,fun t ht=>?_⟩
  have Z := (HN t ht).2
  have G := selected_centroid_edge_list_bound_paired_sites φ (T t*T t) (x t) (y t) hφ0 hφ1 M hM hneM
  have E : (fun e : Fin (2+k)×Fin (2+k)=>dot (X t e.1) (X t e.2)) =
      fun e=>(T t*T t)*dot (pairCenter (x t e.1) (y t e.1)) (pairCenter (x t e.2) (y t e.2)) :=
    funext (fun e=>scale_center_dot (x t) (y t) (T t) e.1 e.2)
  dsimp only at Z G
  rw [E] at Z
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
