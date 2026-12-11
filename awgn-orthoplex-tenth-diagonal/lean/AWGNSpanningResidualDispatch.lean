import AWGNSpanningActualClosure
import AWGNWeightedThreeLimitShape

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum IndexedRank OriginData orthogBlocks countSites)

/-- Residual shapes after closing the genuine positive-spanning triple. -/
def WeightedDegenerateThreeFourResidual {m d : Nat} (base : List (CentroidBlock m)) (k : Nat)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R) : Prop :=
  ∃ H F : List (CentroidBlock m), H.Nodup ∧ F.Nodup ∧ H⊆base ∧
    F⊆base ∧ (∀ B∈H,ω B=0) ∧ (∀ B∈F,0<ω B) ∧
    H.length+F.length=k+2 ∧ (H.length=4 ∨ H.length=3 ∧
      ∃ B∈H, ∃ D∈H, B≠D ∧ ∃ p q:R,0<p ∧ 0<q ∧ ∀ l,p*v B l+q*v D l=0)

theorem weighted_spanning_three_or_degenerate_four_dispatch {m n k : Nat} (hk : 1≤k)
    {V : Fin m→Fin (n+2)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=n)
    (hRank : C.singularCount=k+2)
    (X : Nat→Fin m→Fin (n+2)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (hk0 : 0≤K) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+2)→R)
    (h0 : ∀ t B,0≤w t B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (finite : ∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges
      (fun t=>T t*B.center X t j) (v B j/ω B))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u)
    (res : WeightedThreeFourResidual (centroidBlocks C) k ω v) :
    (∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t)) ∨
      WeightedDegenerateThreeFourResidual (centroidBlocks C) k ω v := by
  classical
  obtain ⟨HH,FF,Hn,Fn,HS,FS,hz,fp,lens,three|four⟩ := res
  · let A : Fin 3→CentroidBlock m := fun i=>HH.get (Fin.cast three.symm i)
    have Az i : A i∈HH := HH.get_mem _
    have Ai (i j : Fin 3) (eq : A i=A j) : i=j := by
      have H := nodup_list_get_inj Hn _ _ eq
      exact Fin.ext (congrArg (fun i : Fin HH.length=>i.val) H)
    have Flen : FF.length=k-1 := by omega
    let F := fun i : Fin (k-1)=>FF.get (Fin.cast Flen.symm i)
    have Fm i : F i∈FF := FF.get_mem _
    have A0 i : ω (A i)=0 := hz _ (Az i)
    have Fp i : 0<ω (F i) := fp _ (Fm i)
    have ne i j : A i≠F j := by
      intro E
      have Z0 := A0 i
      rw [E] at Z0
      have Q := Fp j
      grind only
    have sites := singular_only_centroid_sites_nodup C reg hfull
    have N := all_singular_normalized_centroid_profile_is_normal C hfull reg sites
      X hX T hT ht K cap w ω h0 hw v hv
    have px := all_singular_mixed_centroid_cross_nonpositive C hfull reg ho X hX T K cap w ω v h0 hw hv
    have ma i : coordSize (v (A i))=1 := by
      have H := mass (A i) (HS (Az i))
      rwa [A0,AwgnFieldToolkit.zero_add] at H
    rcases weighted_three_profiles_shape C ho hKept (fun i=>v (A i))
      (fun i=>N (A i) (HS (Az i))) (fun i=>centroid_heavy_self_positive _ (ma i))
      (fun i j ij=>px (A i) (HS (Az i)) (A j) (HS (Az j)) (fun E=>ij (Ai i j E)) (A0 i))
      with ⟨i,j,ij,p,q,hp,hq,opp⟩|⟨det,p,q,r0,hp,hq,hr,dep⟩
    · right
      exact ⟨HH,FF,Hn,Fn,HS,FS,hz,fp,lens,Or.inr ⟨three,A i,Az i,A j,Az j,fun E=>ij (Ai i j E),p,q,hp,hq,opp⟩⟩
    · left
      have HFn : (HH++FF).Nodup := by
        apply List.pairwise_append.mpr
        exact ⟨Hn,Fn,fun a ha b hb e=>by
          have Q := hz a ha
          have P := fp b hb
          rw [e] at Q
          grind only⟩
      have HFsub : HH++FF⊆centroidBlocks C := by
        intro B bm
        rcases List.mem_append.mp bm with H|F
        · exact HS H
        · exact FS F
      have HFlen : (HH++FF).length=(centroidBlocks C).length := by
        rw [List.length_append,centroid_blocks_count,hRank,lens]
      have cov B (bm : B∈centroidBlocks C) (bx : ∀ i,B≠A i) : ∃ j,F j=B := by
        have H := equal_length_nodup_subset_cover _ _ HFn HFsub HFlen bm
        rcases List.mem_append.mp H with J|J
        · obtain ⟨i,hi⟩ := List.get_of_mem J
          exact False.elim (bx (Fin.cast three i) hi.symm)
        · obtain ⟨i,hi⟩ := List.get_of_mem J
          exact ⟨Fin.cast Flen i,hi⟩
      have Finj i j (E : F i=F j) : i=j := by
        have Q := nodup_list_get_inj Fn _ _ E
        exact Fin.ext (congrArg (fun q : Fin FF.length=>q.val) Q)
      let r := fun B=>if h:∃ i,F i=B then (Classical.choose h).succ else 0
      have ra i : r (A i)=0 := by
        have no : ¬∃ j,F j=A i := by rintro ⟨j,h⟩; exact ne i j h.symm
        simp only [r,dite_eq_right no]
      have rf i : r (F i)=i.succ := by
        have yes : ∃ j,F j=F i := ⟨i,rfl⟩
        simp only [r,dite_eq_left yes,Fin.succ_inj]
        exact Finj _ _ (Classical.choose_spec yes)
      have rank : countSites C.singularTails=n := by
        have z : countSites C.regularBlocks=0 := by simp [reg,countSites]
        have p := C.split_cardinalities.1
        have q := C.kept_summary.1
        omega
      have kEq : (k-1)+1=k := by omega
      intro ε he
      have low := all_singular_spanning_three_centroids_lower C hfull reg ho X hX T A F ne
        (fun i=>HS (Az i)) (fun i=>FS (Fm i)) r ra rf cov rank K hk0 ht hT cap
        (fun t i=>w t (A i)) (fun t i=>h0 t (A i))
        (fun i=>by simpa only [A0] using hw (A i) (HS (Az i))) (fun i=>v (A i))
        (fun i j=>v (F i) j/ω (F i)) ma p q r0 hp hq hr det dep
        (fun i j=>by
          have H := hv (A i) (HS (Az i)) j
          unfold centroidCodeScaled
          have E : (fun t=>w t (A i)*(T t*(A i).center X t j))=
              (fun t=>w t (A i)*T t*(A i).center X t j) := by funext t; grind only
          rwa [E])
        (fun i=>finite (F i) (FS (Fm i)) (Fp i))
        φ φ0 φ1 ε he
      rwa [kEq] at low
  · exact Or.inr ⟨HH,FF,Hn,Fn,HS,FS,hz,fp,lens,Or.inl four⟩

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
