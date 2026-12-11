import AWGNGeneralAnyHeavyPrefix
import AWGNAllPairedCanonicalLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec)

set_option maxHeartbeats 1200000 in
theorem general_physical_all_paired_canonical_limit {m : Nat} (hsize : 5≤m)
    (x y : Nat→Fin m→Fin (m+2)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (hraw : ∀ i j,RealConverges (fun t=>pairCenter (x t i) (y t i) j) 0)
    (ha : ∀ i j,RealConverges (fun t=>physicalAxis (x t) (y t) i j) (basisVec (Fin.castAdd 2 i) j))
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((m-2:Nat):R)*((m-2:Nat):R)-((m-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  classical
  apply eventual_lower_via_subsequence
  intro ζ hζ
  let X := fun t=>scaledCenter (x t) (y t) (T t)
  obtain ⟨σ,hσ,ω,v,omg,wL,vL,hm,_,fin⟩ := simultaneous_compact_mixed_scale (fun t=>X (ζ t))
  let r := fun t=>ζ (σ t)
  let w := fun t i=>compactSiteWeight (X (r t)) i
  have wr t i : 0<w t i ∧ w t i≤1 := ⟨compact_weight_positive _ _,compact_weight_le_one _ _⟩
  have sub (z : Nat→R) (p : R) (h : RealConverges z p) : RealConverges (fun t=>z (r t)) p :=
    limit_along_strict_steps _ _ (limit_along_strict_steps _ _ h ζ hζ) σ hσ
  have hTr : DivergesPositively (fun t=>T (r t)) :=
    divergence_along_strict_steps _ (divergence_along_strict_steps _ hT ζ hζ) σ hσ
  obtain ⟨k,p,q,hp,hq,hkn,H⟩ := finite_predicate_to_prefix (fun i=>decide (ω i=0))
  have hz i : ω (p i)=0 ↔ i.val<k := by simpa only [decide_eq_true_eq] using H i
  have hk4 : k≤4 := by
    by_cases Hk : k≤4
    · exact Hk
    · exfalso
      let a : Fin 5→Fin m := fun i=>p (Fin.castLE hsize i)
      have a0 i : ω (a i)=0 := (hz (Fin.castLE hsize i)).mpr (by
        have H := i.isLt
        change i.val<k
        omega)
      have ainj i j (E : a i=a j) : i=j := by
        have Q := (hp (Fin.castLE hsize i)).symm.trans
          ((congrArg q E).trans (hp (Fin.castLE hsize j)))
        exact Fin.ext (congrArg (fun u : Fin m=>u.val) Q)
      have nor := mixed_scale_rescaled_pair_normal
        (fun t=>x (r t)) (fun t=>y (r t)) (fun t=>T (r t)) K w 1 hTr (fun t=>ht (r t)) hk
        (fun t i=>⟨AwgnFieldToolkit.le_of_lt (wr t i).1,(wr t i).2⟩)
        (fun t=>hu (r t)) (fun t=>cap (r t)) v (fun j=>basisVec (Fin.castAdd 2 j))
        (fun i j=>sub _ _ (hraw i j)) vL (fun i j=>sub _ _ (ha i j))
      have vz i j : v i (Fin.castAdd 2 j)=0 := by
        have H := nor i j
        rwa [basis_dot] at H
      let z := fun i=>arbitraryOppositePoint (v (a i))
      have pos i : 0<PlanarAux.score (z i) (z i) := by
        change 0<PlanarAux.score (arbitraryOppositePoint (v (a i))) (arbitraryOppositePoint (v (a i)))
        rw [←arbitrary_opposite_point_score (vz (a i))]
        have P := AwgnFieldProjection.dot_self_nonneg (v (a i))
        by_cases E : dot (v (a i)) (v (a i))=0
        · have Q : v (a i)=fun _=>0 := funext (AwgnFieldProjection.dot_self_eq_zero _ E)
          have M := hm (a i)
          rw [a0 i,Q] at M
          unfold coordSize at M
          simp [realAbs,AwgnFieldProjection.finSum_zero] at M <;> grind
        · grind
      have cp t i j (ne : i≠j) : dot (X (r t) i) (X (r t) j)≤K := by
        obtain ⟨A,B,C,D⟩ := cap (r t) i j ne
        have P := (physical_pair_sharp_box (x (r t)) (y (r t)) (T (r t)) K A B C D).1
        change 0≤K-dot (X (r t) i) (X (r t) j) at P
        grind
      have neg i j (ne : i≠j) : PlanarAux.score (z i) (z j)≤0 := by
        change PlanarAux.score (arbitraryOppositePoint (v (a i))) (arbitraryOppositePoint (v (a j)))≤0
        rw [←arbitrary_opposite_point_score (vz (a i))]
        have P := limit_mul _ _ _ _ (wL (a i)) (wL (a j))
        rw [a0 i,AwgnFieldToolkit.zero_mul] at P
        exact mixed_scale_cross_limit_nonpositive (fun t=>X (r t)) w v K
          (fun t i=>AwgnFieldToolkit.le_of_lt (wr t i).1) cp vL (fun E=>ne (ainj i j E)) P
      exact PlanarAux.no_five_unnormalized_nonacute z pos neg
  let u := appendIndexPermutation (g:=2) p
  let qv := appendIndexPermutation (g:=2) q
  have qu : ∀ i,qv (u i)=i := append_index_perm_inv _ _ hp
  have uq : ∀ i,u (qv i)=i := append_index_perm_inv _ _ hq
  let xs := fun t i j=>x (r t) (p i) (u j)
  let ys := fun t i j=>y (r t) (p i) (u j)
  let ws := fun t i=>if i.val<k then w t (p i) else 1
  let ωs := fun i=>if i.val<k then ω (p i) else 1
  let vs := fun i j=>if i.val<k then v (p i) (u j) else v (p i) (u j)/ω (p i)
  have dp (a b : Fin (m+2)→R) := dot_reindexed_coords a b u qv qu uq
  have hus t i : dot (xs t i) (xs t i)=1 ∧ dot (ys t i) (ys t i)=1 := by
    simpa only [xs,ys,dp] using hu (r t) (p i)
  have caps t i j (ne : i≠j) :
      (T (r t)*T (r t))*dot (xs t i) (xs t j)≤K ∧ (T (r t)*T (r t))*dot (xs t i) (ys t j)≤K ∧
      (T (r t)*T (r t))*dot (ys t i) (xs t j)≤K ∧ (T (r t)*T (r t))*dot (ys t i) (ys t j)≤K := by
    have L := cap (r t) (p i) (p j) (fun H=>ne ((hp i).symm.trans ((congrArg q H).trans (hp j))))
    simpa only [xs,ys,dp] using L
  have ws0 t i : 0<ws t i ∧ ws t i≤1 := by
    unfold ws
    split
    · exact wr t _
    · constructor <;> grind
  have wsL i : RealConverges (fun t=>ws t i) (ωs i) := by
    by_cases G : i.val<k
    · simpa only [ws,ωs,G,ite_true] using wL (p i)
    · simpa only [ws,ωs,G,ite_false] using limit_const (1:R)
  have wzero i (G : i.val<k) : ωs i=0 := by
    simp only [ωs,G,ite_true,(hz i).mpr G]
  have wsone t i (G : k≤i.val) : ws t i=1 := by
    have H : ¬i.val<k := by omega
    simp only [ws,H,ite_false]
  have vsl i j : RealConverges (fun t=>ws t i*scaledCenter (xs t) (ys t) (T (r t)) i j) (vs i j) := by
    have E t : scaledCenter (xs t) (ys t) (T (r t)) i j=X (r t) (p i) (u j) := rfl
    by_cases G : i.val<k
    · simpa only [E,ws,vs,G,ite_true] using vL (p i) (u j)
    · have P : 0<ω (p i) := by
        have A := (omg (p i)).1
        by_cases B : ω (p i)=0
        · exact False.elim (G ((hz i).mp B))
        · grind
      simpa only [E,ws,vs,G,ite_false,Lean.Grind.Semiring.one_mul] using fin (p i) P (u j)
  have nvs i (G : i.val<k) : ∃ j,vs i j≠0 := by
    have mv := hm (p i)
    rw [(hz i).mpr G,AwgnFieldToolkit.zero_add] at mv
    have H : ∃ j,v (p i) j≠0 := by
      by_cases yes : ∃ j,v (p i) j≠0
      · exact yes
      · exfalso
        have Z : v (p i)=(fun _=>0) := by
          funext j
          by_cases F : v (p i) j=0
          · exact F
          · exact False.elim (yes ⟨j,F⟩)
        rw [Z] at mv
        unfold coordSize realAbs at mv
        simp [AwgnFieldProjection.finSum_zero] at mv
        grind
    obtain ⟨j,hj⟩ := H
    refine ⟨qv j,?_⟩
    simpa only [vs,G,ite_true,uq] using hj
  have ax i j : RealConverges (fun t=>physicalAxis (xs t) (ys t) i j) (basisVec (Fin.castAdd 2 i) j) := by
    have h := sub _ _ (ha (p i) (u j))
    rw [canonical_axis_under_reindex p q hp i j] at h
    exact h
  have low := general_physical_any_heavy_prefix_from_limits hsize xs ys (fun t=>T (r t)) K 1 ws ωs k hk4
    hTr (fun t=>ht (r t)) hk ws0 wsL wzero wsone hus caps vs
    (fun i j=>sub _ _ (hraw (p i) (u j))) vsl ax nvs φ hφ0 hφ1
  refine ⟨σ,fun ε he=>?_⟩
  obtain ⟨N,H⟩ := low ε he
  refine ⟨N,fun t ht=>?_⟩
  have L := H t ht
  have Eq := paired_energy_reindex (x (r t)) (y (r t)) φ (T (r t)*T (r t)) p q hp hq
  change orderedTangentEnergy φ (T (r t)*T (r t)) (pairedSites (xs t) (ys t))=
      orderedTangentEnergy φ (T (r t)*T (r t)) (pairedSites (x (r t)) (y (r t))) at Eq
  rw [Eq] at L
  exact L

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
