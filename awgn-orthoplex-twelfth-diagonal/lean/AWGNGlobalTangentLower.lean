import AWGNPhysicalRankOneEnergy

namespace AwgnCompletion
open AwgnFieldProjection (finSum finSum_le finSum_single finSum_nonneg dot countSites)
local notation "R" => RatCompletion

noncomputable def orderedTangentEnergy {m d : Nat}
    (φ : R→R) (s : R) (X : Fin m→Fin d→R) : R :=
  finSum (fun i=>finSum (fun j=>if i=j then 0 else φ (s*dot (X i) (X j))))

theorem finite_sum_entry_le {m : Nat} (f : Fin m→R) (h : ∀ i,0≤f i) (a : Fin m) :
    f a≤finSum f := by
  rw [←finSum_single f a]
  apply finSum_le
  intro i
  split
  · exact AwgnFieldToolkit.le_refl
  · exact h i

theorem tangent_score_le_total {m d : Nat} (φ : R→R) (s : R) (X : Fin m→Fin d→R)
    (hφ0 : ∀ u,0≤φ u) (hφ1 : ∀ u,1+u≤φ u) (i j : Fin m) (h : i≠j) :
    1+s*dot (X i) (X j)≤orderedTangentEnergy φ s X := by
  let F : Fin m→Fin m→R := fun a b=>if a=b then 0 else φ (s*dot (X a) (X b))
  have H a b : 0≤F a b := by
    unfold F
    split
    · exact AwgnFieldToolkit.le_refl
    · exact hφ0 _
  have J := finite_sum_entry_le (F i) (H i) j
  have T := finite_sum_entry_le (fun a=>finSum (F a)) (fun a=>finSum_nonneg _ (H a)) i
  have Q := hφ1 (s*dot (X i) (X j))
  change 1+s*dot (X i) (X j)≤finSum (fun a=>finSum (F a))
  simp only [F,h,ite_false] at J
  grind

theorem convergent_orthoplex_tangent_lower {m d k : Nat} (hm : m=d+k)
    (hk : 1<k) (hd : d≤k+3) (V : Fin m→Fin d→R)
    (hu : ∀ i,dot (V i) (V i)=1) (hz : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (s : Nat→R) (Cmax : R) (hC : 0≤Cmax) (hs : ∀ t,0<s t)
    (hOff : ∀ t i j,i≠j→s t*dot (X t i) (X t j)≤Cmax)
    (hinf : DivergesPositively s)
    (φ : R→R) (hφ0 : ∀ u,0≤φ u) (hφ1 : ∀ u,1+u≤φ u) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (s t) (X t) := by
  obtain ⟨L,O,hPerm,hConn,ho,_⟩ := AwgnFieldProjection.gram_components_with_origins V hm hd hu hz
  obtain ⟨C⟩ := AwgnFieldProjection.rank_origins_exists O hConn
  have hNodup := hPerm.symm.nodup (List.nodup_finRange m)
  have hCount := hPerm.length_eq
  rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange,hm] at hCount
  rcases C.exact_branch hCount hd ho with first|second
  · exact physical_rank_k_ordered_energy C hCount first hk ho hu hConn hNodup hz X hX s Cmax hC hs hOff φ hφ0 hφ1
  · exact physical_rank_one_ordered_energy C hCount second hk ho hu hNodup hConn hz X hX s Cmax hC hs hOff hinf φ hφ0 hφ1

theorem all_unit_sequences_orthoplex_tangent_lower {m d k : Nat}
    (hm : m=d+k) (hk : 1<k) (hd : d≤k+3)
    (X : Nat→Fin m→Fin d→R) (hu : ∀ t i,dot (X t i) (X t i)=1)
    (s : Nat→R) (hs : ∀ t,0<s t) (hinf : AwgnSphere.TendsPositiveInfinity s)
    (φ : R→R) (hφ0 : ∀ u,0≤φ u) (hφ1 : ∀ u,1+u≤φ u) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (s t) (X t) := by
  classical
  intro ε hε
  let K : R := 4*((k:R)*(k:R)-(k:R))
  by_cases good : ∃ N,∀ t,N≤t→K-ε≤orderedTangentEnergy φ (s t) (X t)
  · exact good
  exfalso
  have cf n : ∃ t,n≤t ∧ orderedTangentEnergy φ (s t) (X t)<K-ε := by
    by_cases H : ∃ t,n≤t ∧ orderedTangentEnergy φ (s t) (X t)<K-ε
    · exact H
    exfalso
    apply good
    refine ⟨n,fun t ht=>?_⟩
    by_cases Z : K-ε≤orderedTangentEnergy φ (s t) (X t)
    · exact Z
    · exact False.elim (H ⟨t,ht,by grind⟩)
  let σ : Nat→Nat := fun n=>Classical.choose (cf n)
  have σGe n : n≤σ n := (Classical.choose_spec (cf n)).1
  have σbad n : orderedTangentEnergy φ (s (σ n)) (X (σ n))<K-ε := (Classical.choose_spec (cf n)).2
  let Y := fun n=>X (σ n)
  let t := fun n=>s (σ n)
  have hDiv : AwgnSphere.TendsPositiveInfinity t := by
    intro M
    obtain ⟨N,hN⟩ := hinf M
    exact ⟨N,fun n hn=>hN _ (Nat.le_trans hn (σGe n))⟩
  have hOff n i j (h : i≠j) : t n*dot (Y n i) (Y n j)≤K := by
    have H := tangent_score_le_total φ (s (σ n)) (X (σ n)) hφ0 hφ1 i j h
    have Q := σbad n
    change t n*dot (Y n i) (Y n j)≤K
    dsimp only [t,Y]
    grind
  have hK : 0≤K := by
    have H : (1:R)<(k:R) := by
      change ofRat 1<ofRat (k:Rat)
      apply (rat_lt_iff 1 (k:Rat)).mpr
      exact_mod_cast hk
    have J := AwgnFieldToolkit.mul_nonneg (show 0≤(k:R) by grind) (show 0≤(k:R)-1 by grind)
    dsimp [K]
    grind
  obtain ⟨p,hp,V,hV,hUnit,hz⟩ := AwgnSphere.bounded_scaled_unit_code_subsequence Y t K hK
    (fun n=>hu (σ n)) hDiv (fun i j h=>⟨0,fun n _=>hOff n i j h⟩)
  have Hdiv : DivergesPositively (fun n=>t (p n)) := by
    intro M
    obtain ⟨N,hN⟩ := AwgnSphere.tendsInfinity_subseq t p hp hDiv (M+1)
    exact ⟨N,fun n ht=>by have J:=hN n ht;grind⟩
  obtain ⟨N,hN⟩ := convergent_orthoplex_tangent_lower hm hk hd V hUnit hz
    (fun n=>Y (p n)) hV (fun n=>t (p n)) K hK
    (fun n=>hs (σ (p n))) (fun n=>hOff (p n)) Hdiv φ hφ0 hφ1 (ε/2) (by grind)
  have P := hN N (Nat.le_refl N)
  have Q := σbad (p N)
  dsimp only [t,Y] at P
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
