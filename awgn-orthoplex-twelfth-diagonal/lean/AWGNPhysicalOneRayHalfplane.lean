import AWGNMixedScaleNormalLimits
import AWGNDirectionalHalfPlaneFour
import AWGNListPairedEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec)

theorem physical_one_ray_halfplane_lower
    (x y : Nat→Fin 5→Fin (5+2)→R) (T : Nat→R) (K B : R)
    (w : Nat→Fin 5→R)
    (hT : DivergesPositively T) (hT0 : ∀ n,0<T n) (hK : 0≤K)
    (hw : ∀ t i,0≤w t i ∧ w t i≤B)
    (hwL : RealConverges (fun t=>w t 0) 0)
    (hw₁ : ∀ t (j : Fin 4),w t j.succ=1)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (v : Fin 5→Fin (5+2)→R)
    (hraw : ∀ i k,RealConverges (fun t=>pairCenter (x t i) (y t i) k) 0)
    (hv : ∀ i k,RealConverges (fun t=>w t i*scaledCenter (x t) (y t) (T t) i k) (v i k))
    (ha : ∀ j k,RealConverges (fun t=>physicalAxis (x t) (y t) j k) (basisVec (Fin.castAdd 2 j) k))
    (hne : 0<PlanarAux.score (normalPoint (v 0)) (normalPoint (v 0)))
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      24-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  let X := fun t=>scaledCenter (x t) (y t) (T t)
  have H := mixed_scale_rescaled_pair_normal x y T K w B hT hT0 hK hw hu cap v
    (fun j=>basisVec (Fin.castAdd 2 j)) hraw hv ha
  have V (i j : Fin 5) : v i (Fin.castAdd 2 j)=0 := by
    have G := H i j
    rwa [basis_dot] at G
  have hc t i j (ne : i≠j) : dot (X t i) (X t j)≤K := by
    obtain ⟨A,B,C,D⟩ := cap t i j ne
    have F := (physical_pair_sharp_box (x t) (y t) (T t) K A B C D).1
    change 0≤K-dot (X t i) (X t j) at F
    grind
  have cross (j : Fin 4) : PlanarAux.score (normalPoint (v 0)) (normalPoint (v j.succ))≤0 := by
    rw [←normal_point_score (V 0)]
    have P : RealConverges (fun t=>w t 0*w t j.succ) 0 := by
      have E : (fun t=>w t 0*w t j.succ)=(fun t=>w t 0) := by
        funext t
        rw [hw₁ t j]
        grind
      rwa [E]
    exact mixed_scale_cross_limit_nonpositive X w v K (fun t i=>(hw t i).1) hc hv
      (Fin.succ_ne_zero j).symm P
  obtain ⟨L,len,hL,ne,hscore⟩ :=
    PlanarAux.directional_halfplane_four_selector (normalPoint (v 0)) (fun j=>normalPoint (v j.succ)) hne cross
  let M : List (Fin 5×Fin 5) := L.map (fun e=>(e.1.succ,e.2.succ))
  have hM : NoMixedOrientation M := no_mixed_orientation_lift L Fin.succ
    (fun _ _ h=>Fin.succ_inj.mp h) hL
  have hneM e (he : e∈M) : e.1≠e.2 := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    exact fun eq=>ne q hq (Fin.succ_inj.mp eq)
  have lenM : M.length=3 := by dsimp [M]; rwa [List.length_map]
  have cover i j : RealConverges (fun t=>X t (Fin.succ i) j) (v i.succ j) := by
    have G := hv i.succ j
    have F : (fun t=>w t i.succ*X t i.succ j)=(fun t=>X t i.succ j) := by
      funext t
      rw [hw₁ t i]
      grind
    rwa [F] at G
  have sM : 0≤(M.map (fun e=>dot (v e.1) (v e.2))).foldr (·+·) 0 := by
    simp only [M,List.map_map]
    change 0≤(L.map (fun e=>dot (v e.1.succ) (v e.2.succ))).foldr (·+·) 0
    have E : (fun (e : Fin 4×Fin 4)=>dot (v e.1.succ) (v e.2.succ))=
        (fun e=>PlanarAux.score (normalPoint (v e.1.succ)) (normalPoint (v e.2.succ))) := by
      funext e
      exact normal_point_score (V _)
    rw [E]
    exact hscore
  have ell := limit_fixed_list_fold M (fun t e=>dot (X t e.1) (X t e.2)) (fun e=>dot (v e.1) (v e.2))
    (fun e he=>by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
      exact limit_dot _ _ _ _ (cover q.1) (cover q.2))
  intro ε hε
  obtain ⟨N,hN⟩ := ell (ε/8) (by grind)
  refine ⟨N,fun t ht=>?_⟩
  have Z := (hN t ht).2
  have G := selected_centroid_edge_list_bound_paired_sites φ (T t*T t) (x t) (y t) hφ0 hφ1 M hM hneM
  simp only [lenM] at G
  have E : (fun e : Fin 5×Fin 5=>dot (X t e.1) (X t e.2))=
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
