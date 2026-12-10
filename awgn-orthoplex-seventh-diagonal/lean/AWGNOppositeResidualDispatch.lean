import AWGNOppositeActualClosure
import AWGNFifthHeavyResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum IndexedRank OriginData orthogBlocks countSites)

theorem equal_length_nodup_subset_cover {α : Type} (X Y : List α)
    (hn : X.Nodup) (hs : X⊆Y) (h : X.length=Y.length) : Y⊆X := by
  intro b bm
  by_cases p : b∈X
  · exact p
  · have n : (b::X).Nodup := List.nodup_cons.mpr ⟨p,hn⟩
    have sub : b::X⊆Y := by
      intro x q
      rcases List.mem_cons.mp q with rfl|u
      · exact bm
      · exact hs u
    have L := List.Nodup.length_le_of_subset n sub
    simp only [List.length_cons] at L
    omega

/-- Remaining cases after an actual all-singular opposite pair is closed. -/
def WeightedThreeFourResidual {m d : Nat} (base : List (CentroidBlock m)) (k : Nat)
    (ω : CentroidBlock m→R) (_ : CentroidBlock m→Fin d→R) : Prop :=
  ∃ H F : List (CentroidBlock m), H.Nodup ∧ F.Nodup ∧ H⊆base ∧
    F⊆base ∧ (∀ B∈H,ω B=0) ∧ (∀ B∈F,0<ω B) ∧
    H.length+F.length=k+2 ∧ (H.length=3 ∨ H.length=4)

theorem weighted_opposite_or_three_four_dispatch {m n k : Nat} (hk : 1≤k)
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
    (res : WeightedHeavyResidual (centroidBlocks C) k ω v) :
    (∀ ε:R,0<ε→∃ N,∀ t,N≤t→
        4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t)) ∨
      WeightedThreeFourResidual (centroidBlocks C) k ω v := by
  classical
  obtain ⟨HH,FF,Hn,Fn,HS,FS,hz,fp,lens,⟨a,b,ab,opp⟩|threeFour⟩ := res
  · left
    let A : Fin 2→CentroidBlock m := fun i : Fin 2=>Fin.cases a (fun _=>b) i
    have Az i : A i∈HH := by
      have E : i=0 ∨ i=1 := by omega
      rcases E with E|E <;> subst i
      · change a∈HH; simp [ab]
      · change b∈HH; simp [ab]
    have Flen : FF.length=k := by rw [ab] at lens; simp at lens; omega
    let F := fun i : Fin k=>FF.get (Fin.cast Flen.symm i)
    have Fm i : F i∈FF := FF.get_mem _
    have A0 i : ω (A i)=0 := hz _ (Az i)
    have Fp i : 0<ω (F i) := fp _ (Fm i)
    have ne i j : A i≠F j := by
      intro E
      have Z0 := A0 i
      rw [E] at Z0
      have Q := Fp j
      grind only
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
      · rw [ab] at J
        have JJ : B=a ∨ B=b := by simpa using J
        rcases JJ with E|E
        · exact False.elim (bx 0 E)
        · exact False.elim (bx 1 E)
      · obtain ⟨i,hi⟩ := List.get_of_mem J
        exact ⟨Fin.cast Flen i,hi⟩
    have Finj i j (E : F i=F j) : i=j := by
      have Q := nodup_list_get_inj Fn _ _ E
      exact Fin.ext (congrArg (fun q : Fin FF.length=>q.val) Q)
    have r0 (B : CentroidBlock m) : (∃ i,F i=B)∨(¬∃ i,F i=B) := Classical.em _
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
    have ma i : coordSize (v (A i))=1 := by
      have H := mass (A i) (HS (Az i))
      rwa [A0,AwgnFieldToolkit.zero_add] at H
    have hOpp : ∃ p q:R,0<p ∧ 0<q ∧ ∀ j,p*v (A 0) j+q*v (A 1) j=0 := opp
    apply all_singular_opposite_heavy_centroids_lower hk C hfull reg ho X hX T A F ne
      (fun i=>HS (Az i)) (fun i=>FS (Fm i)) r ra rf cov rank K hk0 ht hT cap
      (fun t i=>w t (A i)) (fun t i=>h0 t (A i)) _ (fun i=>v (A i))
      (fun i j=>v (F i) j/ω (F i)) ma hOpp _ _ φ φ0 φ1
    · intro i
      simpa only [A0] using hw (A i) (HS (Az i))
    · intro i j
      have H := hv (A i) (HS (Az i)) j
      unfold centroidCodeScaled
      have E : (fun t=>w t (A i)*(T t*(A i).center X t j))=
          (fun t=>w t (A i)*T t*(A i).center X t j) := by funext t; grind only
      rwa [E]
    · exact fun i=>finite (F i) (FS (Fm i)) (Fp i)
  · exact Or.inr ⟨HH,FF,Hn,Fn,HS,FS,hz,fp,lens,threeFour⟩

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
