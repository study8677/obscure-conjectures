import AWGNAllPairedPrefixCases

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot basisVec)

set_option maxHeartbeats 1200000 in
theorem physical_all_paired_canonical_limit
    (x y : Nat→Fin 5→Fin (5+2)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (hraw : ∀ i j,RealConverges (fun t=>pairCenter (x t i) (y t i) j) 0)
    (ha : ∀ i j,RealConverges (fun t=>physicalAxis (x t) (y t) i j) (basisVec (Fin.castAdd 2 i) j))
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      24-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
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
  obtain ⟨a,pa⟩ := physical_five_has_finite_normalized_weight
    (fun t=>x (r t)) (fun t=>y (r t)) (fun t=>T (r t)) K 1 w ω v hTr (fun t=>ht (r t)) hk
    (fun t i=>⟨AwgnFieldToolkit.le_of_lt (wr t i).1,(wr t i).2⟩) wL hm (fun t=>hu (r t)) (fun t=>cap (r t))
    (fun i j=>sub _ _ (hraw i j)) vL (fun i j=>sub _ _ (ha i j))
  obtain ⟨k,p,q,hp,hq,hkn,H⟩ := finite_predicate_to_prefix (fun i=>decide (ω i=0))
  have hz i : ω (p i)=0 ↔ i.val<k := by simpa only [decide_eq_true_eq] using H i
  have hk4 : k≤4 := by
    by_cases Kk : k≤4
    · exact Kk
    · have ne := (q a).isLt
      have B := (hz (q a)).mpr (by omega)
      rw [hq] at B
      grind
  let u := appendIndexPermutation (g:=2) p
  let qv := appendIndexPermutation (g:=2) q
  have qu : ∀ i,qv (u i)=i := append_index_perm_inv _ _ hp
  have uq : ∀ i,u (qv i)=i := append_index_perm_inv _ _ hq
  let xs := fun t i j=>x (r t) (p i) (u j)
  let ys := fun t i j=>y (r t) (p i) (u j)
  let ws := fun t i=>if i.val<k then w t (p i) else 1
  let ωs := fun i=>if i.val<k then ω (p i) else 1
  let vs := fun i j=>if i.val<k then v (p i) (u j) else v (p i) (u j)/ω (p i)
  have dp (a b : Fin (5+2)→R) := dot_reindexed_coords a b u qv qu uq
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
  have low := physical_any_heavy_prefix_from_limits xs ys (fun t=>T (r t)) K 1 ws ωs k hk4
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
