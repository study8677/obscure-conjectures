import AWGNDegenerateThreeReindex

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec)

def shortRaySwap (i : Fin 3) : Fin 3 := if i=1 then 2 else if i=2 then 1 else i
def shortRayRotate (i : Fin 3) : Fin 3 := ⟨(i.val+1)%3,by omega⟩
def shortRayUnrotate (i : Fin 3) : Fin 3 := ⟨(i.val+2)%3,by omega⟩

theorem physical_three_heavy_prefix_from_limits
    (x y : Nat→Fin 5→Fin (5+2)→R) (T : Nat→R) (K B : R)
    (w : Nat→Fin 5→R) (ω : Fin 5→R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hw : ∀ t i,0<w t i ∧ w t i≤B)
    (hwL : ∀ i,RealConverges (fun t=>w t i) (ω i))
    (hh : ∀ i : Fin 3,ω (spanThreeIndex i)=0)
    (hfin : ∀ t r,w t (degenerateFinite r)=1)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (v : Fin 5→Fin (5+2)→R)
    (hraw : ∀ i k,RealConverges (fun t=>pairCenter (x t i) (y t i) k) 0)
    (hv : ∀ i k,RealConverges (fun t=>w t i*scaledCenter (x t) (y t) (T t) i k) (v i k))
    (ha : ∀ j k,RealConverges (fun t=>physicalAxis (x t) (y t) j k) (basisVec (Fin.castAdd 2 j) k))
    (hnz : ∀ i : Fin 3,∃ j,v (spanThreeIndex i) j≠0)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      24-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  let X := fun t=>scaledCenter (x t) (y t) (T t)
  have canon i : ∀ j,dot (v i) (basisVec (Fin.castAdd 2 j))=0 :=
    mixed_scale_rescaled_pair_normal x y T K w B hT ht hk
      (fun t i=>⟨AwgnFieldToolkit.le_of_lt (hw t _).1,(hw t _).2⟩)
      hu cap v (fun j=>basisVec (Fin.castAdd 2 j)) hraw hv ha i
  have headv i j : v i (Fin.castAdd 2 j)=0 := by
    have E := canon i j
    rwa [basis_dot] at E
  let zs := fun i : Fin 3=>normalPoint (v (spanThreeIndex i))
  have positive (i : Fin 3) : 0<PlanarAux.score (zs i) (zs i) := by
    dsimp only [zs]
    rw [←normal_point_score (headv (spanThreeIndex i))]
    have H := AwgnFieldProjection.dot_self_nonneg (v (spanThreeIndex i))
    by_cases E : dot (v (spanThreeIndex i)) (v (spanThreeIndex i))=0
    · obtain ⟨j,hj⟩ := hnz i
      exact False.elim (hj (AwgnFieldProjection.dot_self_eq_zero _ E j))
    · grind
  have cp t i j (ne : i≠j) : dot (X t i) (X t j)≤K := by
    obtain ⟨A,B,C,D⟩ := cap t i j ne
    have F := (physical_pair_sharp_box (x t) (y t) (T t) K A B C D).1
    change 0≤K-dot (X t i) (X t j) at F
    grind
  have cross (i j : Fin 3) (ne : i≠j) : PlanarAux.score (zs i) (zs j)≤0 := by
    dsimp only [zs]
    rw [←normal_point_score (headv (spanThreeIndex i))]
    have P := limit_mul _ _ _ _ (hwL (spanThreeIndex i)) (hwL (spanThreeIndex j))
    rw [hh i,AwgnFieldToolkit.zero_mul] at P
    exact mixed_scale_cross_limit_nonpositive X w v K
      (fun t i=>AwgnFieldToolkit.le_of_lt (hw t i).1) cp hv
      (fun E=>ne (Fin.ext (congrArg (fun r : Fin 5=>r.val) E))) P
  have C := PlanarAux.three_nonacute_nonzero_positive_span_or_opposite (zs 0) (zs 1) (zs 2)
    (positive 0) (positive 1) (positive 2) (cross 0 1 (by decide)) (cross 0 2 (by decide)) (cross 1 2 (by decide))
  have d (p q : Fin 3→Fin 3) (hp : ∀ i,q (p i)=i) (hq : ∀ i,p (q i)=i)
      (H : PlanarAux.OppositePlanarRays (zs (p 0)) (zs (p 1))) :=
    physical_degenerate_three_opposite_after_reindex x y T K B w ω hT ht hk hw hwL
      (fun i=>hh (Fin.castAdd 1 i)) (hh 2) hfin hu cap v hraw hv ha
      (fun i=>hnz (Fin.castAdd 1 i)) (hnz 2) p q hp hq H φ hφ0 hφ1
  rcases C with H|H|H|⟨det,p,q,u,hp,hq,hu',hx,hy⟩
  · exact d id id (fun _=>rfl) (fun _=>rfl) H
  · exact d shortRaySwap shortRaySwap (by decide) (by decide) H
  · exact d shortRayRotate shortRayUnrotate (by decide) (by decide) H
  · exact physical_three_spanning_from_rescaled_limits x y T K B w ω hT ht hk hw hwL
      hh hfin hu cap v hraw hv ha hnz p q u hp hq hu' det hx hy φ hφ0 hφ1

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
