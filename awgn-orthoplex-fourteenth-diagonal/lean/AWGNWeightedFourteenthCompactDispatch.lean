import AWGNOneHeavyWeightedGeneral
import AWGNGeneralNonacuteCount
import AWGNWeightedHeavyDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot IndexedRank OriginData orthogBlocks countSites gathered)

theorem weighted_fourteenth_compact_dispatch {m a k : Nat} (hk : 1≤k)
    {V : Fin m→Fin (a+7)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=a)
    (hRank : C.singularCount=k+7)
    (X : Nat→Fin m→Fin (a+7)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (a+7)→R)
    (h0 : ∀ t B,0≤w t B) (w0 : ∀ B∈centroidBlocks C,0≤ω B)
    (hw : ∀ B∈centroidBlocks C,RealConverges (fun t=>w t B) (ω B))
    (hv : ∀ B∈centroidBlocks C,∀ j,RealConverges (fun t=>w t B*T t*B.center X t j) (v B j))
    (mass : ∀ B∈centroidBlocks C,ω B+coordSize (v B)=1)
    (finite : ∀ B∈centroidBlocks C,0<ω B→∀ j,RealConverges
      (fun t=>T t*B.center X t j) (v B j/ω B))
    (φ : R→R) (φ0 : ∀ u,0≤φ u) (φ1 : ∀ u,1+u≤φ u) :
    (∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((k:R)*(k:R)-(k:R))-ε≤orderedTangentEnergy φ (T t*T t) (X t)) ∨
    ∃ H F : List (CentroidBlock m), H.Nodup ∧ F.Nodup ∧ H⊆centroidBlocks C ∧
      F⊆centroidBlocks C ∧ (∀ B∈H,ω B=0) ∧ (∀ B∈F,0<ω B) ∧
      H.length+F.length=k+7 ∧ 2≤H.length ∧ H.length≤14 := by
  classical
  let base := centroidBlocks C
  let P : CentroidBlock m→Bool := fun B=>decide (ω B=0)
  let H := base.filter P
  let F := base.filter (fun i=> !P i)
  have ss := singular_only_centroid_sites_nodup C reg hfull
  have bn : base.Nodup := centroid_list_nodup_of_origins _ ss
  have HS : H⊆base := fun _ h=> (List.mem_filter.mp h).1
  have FS : F⊆base := fun _ h=> (List.mem_filter.mp h).1
  have Hn : H.Nodup := List.Pairwise.filter _ bn
  have Fn : F.Nodup := List.Pairwise.filter _ bn
  have hz B (h : B∈H) : ω B=0 := by
    have J := (List.mem_filter.mp h).2
    simpa [P] using J
  have fp B (h : B∈F) : 0<ω B := by
    have J := (List.mem_filter.mp h).2
    have E : ω B≠0 := by simpa [P] using J
    have N := w0 B (FS h)
    grind
  have Hmem B (bm : B∈base) (bz : ω B=0) : B∈H :=
    List.mem_filter.mpr ⟨bm,by simp [P,bz]⟩
  have lens : H.length+F.length=k+7 :=
    (filter_complement_length P base).trans ((centroid_blocks_count C).trans hRank)
  have nn := all_singular_normalized_centroid_profile_is_normal C hfull reg ss
    X hX T hT ht K cap w ω h0 hw v hv
  have px := all_singular_mixed_centroid_cross_nonpositive C hfull reg ho X hX T K cap w ω v h0 hw hv
  have J := AwgnFieldProjection.independent_gathered C.keptBlocks C.kept_summary.2.2.1
    (C.kept_orthogonal ho)
  let G := fun i : Fin a=>gathered C.keptBlocks (Fin.cast hKept.symm i)
  obtain ⟨Q,hQ⟩ := independent_rows_normal_is_fixed_tail G (independent_rows_cast hKept.symm _ J)
  have qzero i (im : i∈base) l : Q.run (v i) (Fin.castAdd 7 l)=0 := by
    apply hQ (v i) _ l
    intro j
    dsimp [G]
    rw [C.keptOrigins.orderedIx_gathered]
    exact nn i im _
  have hpos i (im : i∈H) : 0<dot (v i) (v i) := by
    apply centroid_heavy_self_positive
    have M := mass i (HS im)
    rwa [hz i im,AwgnFieldToolkit.zero_add] at M
  let F5 := fun (B : CentroidBlock m) (i : Fin 7)=>Q.run (v B) (Fin.natAdd a i)
  have tails i (im : i∈base) j : dot (F5 i) (F5 j)=dot (v i) (v j) := by
    have eq : dot (Q.run (v i)) (Q.run (v j))=dot (F5 i) (F5 j) := by
      unfold dot
      rw [AwgnFieldProjection.finSum_partition (m:=a) (k:=7)]
      have h : (fun l : Fin a=>Q.run (v i) (Fin.castAdd 7 l)*Q.run (v j) (Fin.castAdd 7 l))=fun _=>0 := by
        funext l
        rw [qzero i im l,AwgnFieldToolkit.zero_mul]
      rw [h,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add]
    rw [Q.dot_preserve] at eq
    exact eq.symm
  have max10 : H.length≤14 := by
    apply nonacute_nonzero_count_general (fun i : Fin H.length=>F5 (H.get i))
    · intro i
      rw [tails _ (HS (H.get_mem i))]
      exact hpos _ (H.get_mem i)
    · intro i j ij
      rw [tails _ (HS (H.get_mem i))]
      exact px _ (HS (H.get_mem i)) _ (HS (H.get_mem j))
        (fun eq=>ij (nodup_list_get_inj Hn _ _ eq)) (hz _ (H.get_mem i))
  by_cases Z : H.length=0
  · left
    apply all_singular_finite_centroid_limit_general hk C hfull reg ho hKept hRank X hX T hT ht K cap
      (fun B l=>v B l/ω B) _ φ φ0 φ1
    intro B bm
    apply finite B bm
    have N := w0 B bm
    have ne : ω B≠0 := by
      intro E
      have bad := Hmem B bm E
      rw [List.length_eq_zero_iff.mp Z] at bad
      simp at bad
    grind only
  · by_cases S : H.length=1
    · have hs' : ∃ A,H=[A] := List.length_eq_one_iff.mp S
      obtain ⟨A,EA⟩ := hs'
      have am : A∈H := by simp [EA]
      left
      exact all_singular_one_heavy_weighted_general (d:=6) hk C hfull reg ho hKept X hX T hT ht K cap
        w ω v h0 hw hv A (HS am) (hz A am)
        (by have M := mass A (HS am); rwa [hz A am,AwgnFieldToolkit.zero_add] at M)
        F Fn (by omega) FS fp φ φ0 φ1
    · exact Or.inr ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,by omega,max10⟩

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
