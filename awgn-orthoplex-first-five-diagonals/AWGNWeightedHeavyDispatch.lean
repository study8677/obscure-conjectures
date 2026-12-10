import AWGNIndexedCentroidProfiles

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
open AwgnFieldProjection (dot IndexedRank OriginData orthogBlocks countSites gathered)

theorem filter_complement_length {α : Type} (P : α→Bool) (L : List α) :
    (L.filter P).length + (L.filter (fun i=> !P i)).length = L.length := by
  induction L with
  | nil => rfl
  | cons x L IH => cases H : P x <;> simp [H] <;> omega

theorem centroid_heavy_self_positive {d : Nat} (v : Fin d→R) (h : coordSize v=1) :
    0<dot v v := by
  have N := AwgnFieldProjection.dot_self_nonneg v
  by_cases E : dot v v=0
  · have G := funext (AwgnFieldProjection.dot_self_eq_zero _ E)
    rw [G] at h
    unfold coordSize at h
    simp [realAbs,AwgnFieldProjection.finSum_zero] at h <;> grind
  · grind

theorem list_orthogonal_profiles_at_most_four {α : Type} {a : Nat} (H : List α) (hn : H.Nodup)
    (v : α→Fin (a+2)→R)
    (norm : ∀ i∈H,(0:R)<dot (v i) (v i))
    (cross : ∀ i∈H,∀ j∈H,i≠j→dot (v i) (v j)≤0)
    (normal : ∀ i∈H,∀ l : Fin a,v i (Fin.castAdd 2 l)=0) : H.length≤4 := by
  by_cases J : 5≤H.length
  · let f := fun i : Fin 5=>H.get (Fin.castLE J i)
    have mem i : f i∈H := H.get_mem _
    have inj i j (E : f i=f j) : i=j := by
      have D := nodup_list_get_inj hn _ _ E
      have L := congrArg Fin.val D
      exact Fin.ext L
    have bad : False := by
      apply PlanarAux.no_five_unnormalized_nonacute (fun i=>arbitraryOppositePoint (v (f i)))
      · intro i
        rw [←arbitrary_opposite_point_score (normal _ (mem i))]
        exact norm _ (mem i)
      · intro i j ne
        rw [←arbitrary_opposite_point_score (normal _ (mem i))]
        exact cross _ (mem i) _ (mem j) (fun E=>ne (inj _ _ E))
    exact False.elim bad
  · omega

/-- Once a compact profile is extracted, the only residual types are two
dependent heavy rays, three heavy rays, or four heavy rays. -/
theorem weighted_centroid_compact_dispatch {m a k : Nat} (hk : 1≤k)
    {V : Fin m→Fin (a+2)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (hKept : countSites C.keptBlocks=a)
    (hRank : C.singularCount=k+2)
    (X : Nat→Fin m→Fin (a+2)→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (hT : DivergesPositively T) (ht : ∀ t,0<T t)
    (K : R) (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (a+2)→R)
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
      H.length+F.length=k+2 ∧
      ((∃ A B,H=[A,B] ∧ ∃ p q : R,0<p ∧ 0<q ∧
        ∀ j,p*v A j+q*v B j=0)
        ∨ H.length=3 ∨ H.length=4) := by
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
  have lens : H.length+F.length=k+2 :=
    (filter_complement_length P base).trans ((centroid_blocks_count C).trans hRank)
  have nn := all_singular_normalized_centroid_profile_is_normal C hfull reg ss
    X hX T hT ht K cap w ω h0 hw v hv
  have px := all_singular_mixed_centroid_cross_nonpositive C hfull reg ho X hX T K cap w ω v h0 hw hv
  have J := AwgnFieldProjection.independent_gathered C.keptBlocks C.kept_summary.2.2.1
    (C.kept_orthogonal ho)
  let G := fun i : Fin a=>gathered C.keptBlocks (Fin.cast hKept.symm i)
  obtain ⟨Q,hQ⟩ := independent_rows_normal_is_fixed_plane G (independent_rows_cast hKept.symm _ J)
  have qzero i (im : i∈base) l : Q.run (v i) (Fin.castAdd 2 l)=0 := by
    apply hQ (v i) _ l
    intro j
    dsimp [G]
    rw [C.keptOrigins.orderedIx_gathered]
    exact nn i im _
  have hpos i (im : i∈H) : 0<dot (v i) (v i) := by
    apply centroid_heavy_self_positive
    have M := mass i (HS im)
    rwa [hz i im,AwgnFieldToolkit.zero_add] at M
  have max4 : H.length≤4 := by
    apply list_orthogonal_profiles_at_most_four H Hn (fun i=>Q.run (v i))
    · intro i im
      rw [Q.dot_preserve]
      exact hpos i im
    · intro i im j jm ne
      rw [Q.dot_preserve]
      exact px i (HS im) j (HS jm) ne (hz i im)
    · exact fun i im l=>qzero i (HS im) l
  have shape : H.length=0 ∨ H.length=1 ∨ H.length=2 ∨ H.length=3 ∨ H.length=4 := by omega
  rcases shape with Z|S|D|TH|FO
  · left
    apply all_singular_finite_centroid_limit_lower hk C hfull reg ho hKept hRank X hX T hT ht K cap
      (fun B l=>v B l/ω B) _ φ φ0 φ1
    intro B bm
    apply finite B bm
    have N := w0 B bm
    have ne : ω B≠0 := by
      intro E
      have bad := Hmem B bm E
      rw [List.length_eq_zero_iff.mp Z] at bad
      simp at bad
    grind
  · have hz' : ∃ A,H=[A] := by
      cases E : H with
      | nil => simp [E] at S
      | cons A L =>
        have eq : L.length=0 := by have L := congrArg List.length E; simp only [List.length_cons] at L; omega
        exact ⟨A,by rw [List.length_eq_zero_iff.mp eq]⟩
    obtain ⟨A,EA⟩ := hz'
    have am : A∈H := by simp [EA]
    left
    exact all_singular_one_heavy_weighted_lower hk C hfull reg ho hKept X hX T hT ht K cap
      w ω v h0 hw hv A (HS am) (hz A am)
      (by have M := mass A (HS am); rwa [hz A am,AwgnFieldToolkit.zero_add] at M)
      F Fn (by omega) FS fp φ φ0 φ1
  · have hd' : ∃ A B,H=[A,B] := by
      cases E : H with
      | nil => simp [E] at D
      | cons A L =>
        cases U : L with
        | nil => simp [E,U] at D
        | cons B M =>
          have eq : M.length=0 := by have L := congrArg List.length (E.trans (congrArg (List.cons A) U)); simp only [List.length_cons] at L; omega
          exact ⟨A,B,by rw [List.length_eq_zero_iff.mp eq]⟩
    obtain ⟨A,B,EA⟩ := hd'
    have am : A∈H := by simp [EA]
    have bm : B∈H := by simp [EA]
    have ne : A≠B := by simpa [EA] using Hn
    let det := dot (v A) (v A)*dot (v B) (v B)-dot (v A) (v B)*dot (v A) (v B)
    by_cases dk : 0<det
    · left
      exact all_singular_two_independent_heavy_weighted_lower hk C hfull reg ho hKept X hX T hT ht K cap
        w ω v h0 hw hv A B (HS am) (HS bm) (hz A am) (hz B bm) ne dk
        F Fn (by omega) FS fp φ φ0 φ1
    · right
      let P := fun i=>arbitraryOppositePoint (Q.run (v i))
      have dP i j (im : i∈base) : PlanarAux.score (P i) (P j)=dot (v i) (v j) := by
        unfold P
        rw [←arbitrary_opposite_point_score (qzero i im),Q.dot_preserve]
      let wperp := PlanarAux.perp (P A) (P B)
      have Id : wperp*wperp=det := by
        have D : wperp*wperp+PlanarAux.score (P A) (P B)*PlanarAux.score (P A) (P B)=
            PlanarAux.score (P A) (P A)*PlanarAux.score (P B) (P B) := by
          unfold wperp PlanarAux.score PlanarAux.perp
          grind
        rw [dP A B (HS am),dP A A (HS am),dP B B (HS bm)] at D
        dsimp [det]
        grind
      have wz : wperp=0 := by
        have le : wperp*wperp≤0 := by rw [Id]; grind only
        by_cases P : wperp=0
        · exact P
        · by_cases Q : 0<wperp
          · have H := AwgnFieldToolkit.mul_pos Q Q
            grind only
          · have Q' : 0< -wperp := by grind only
            have H := AwgnFieldToolkit.mul_pos Q' Q'
            grind only
      obtain ⟨p,q,hp,hq,xx,yy⟩ := PlanarAux.collinear_nonacute_nonzero_are_opposite (P A) (P B)
        (by rw [dP A A (HS am)]; exact hpos A am) (by rw [dP B B (HS bm)]; exact hpos B bm)
        (by rw [dP A B (HS am)]; exact px A (HS am) B (HS bm) ne (hz A am)) wz
      have projected : ∀ j,p*Q.run (v A) j+q*Q.run (v B) j=0 := by
        intro j
        refine Fin.addCases (fun l=>?_) (fun l=>?_) j
        · rw [qzero A (HS am),qzero B (HS bm)]
          grind
        · have E : l=0 ∨ l=1 := by omega
          rcases E with E|E <;> subst l
          · exact xx
          · exact yy
      have kernel : Q.run (fun j=>p*v A j+q*v B j)=fun _=>0 := by
        change Q.run (vectorMix (v A) (v B) p q)=_
        rw [Q.mix_preserve]
        exact funext projected
      have full : ∀ j,p*v A j+q*v B j=0 := by
        let z := fun j=>p*v A j+q*v B j
        have D : dot z z=0 := by
          rw [←Q.dot_preserve z z]
          change dot (Q.run _) (Q.run _)=0
          rw [kernel]
          unfold dot
          simp only [AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero]
        exact AwgnFieldProjection.dot_self_eq_zero _ D
      exact ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,Or.inl ⟨A,B,EA,p,q,hp,hq,full⟩⟩
  · exact Or.inr ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,Or.inr (Or.inl TH)⟩
  · exact Or.inr ⟨H,F,Hn,Fn,HS,FS,hz,fp,lens,Or.inr (Or.inr FO)⟩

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
