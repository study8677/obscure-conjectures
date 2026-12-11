import AWGNWeightedFrameLabels

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot IndexedRank OriginData orthogBlocks coordinates)
open AwgnFieldToolkit (mul_nonneg le_of_lt mul_le_mul_of_nonneg_right mul_le_mul_of_nonneg_left)

noncomputable def centroidFrameRow {m d : Nat} (X : Nat→Fin m→Fin d→R)
    (c : ∀ B : CentroidBlock m,Nat→Fin B.n→Fin B.n→R)
    (t : Nat) (a : CentroidRow m) : Fin d→R :=
  coordinates (affineDifferences (a.1.points X t)) (c a.1 t a.2)

theorem centroid_frame_same_owner_orthogonality {m d : Nat}
    (X : Nat→Fin m→Fin d→R) (c : ∀ B : CentroidBlock m,Nat→Fin B.n→Fin B.n→R)
    (t : Nat) (a b : CentroidRow m) (same : a.1=b.1) (ne : a≠b)
    (h : ∀ i j : Fin a.1.n,i≠j→
      dot (centroidFrameRow X c t ⟨a.1,i⟩) (centroidFrameRow X c t ⟨a.1,j⟩)=0) :
    dot (centroidFrameRow X c t a) (centroidFrameRow X c t b)=0 := by
  rcases a with ⟨A,i⟩
  rcases b with ⟨B,j⟩
  change A=B at same
  subst B
  exact h i j (fun E=>ne (by subst j;rfl))

theorem centroid_deficit_profile_bound {d : Nat} (x y : Fin d→R) (K : R) (hk : 0≤K) :
    K-dot x y≤(K+1)*(1+coordSize x)*(1+coordSize y) := by
  have H := coord_dot_size_bound x y
  have p := coord_size_nonnegative x
  have q := coord_size_nonnegative y
  have a := mul_nonneg hk p
  have b := mul_nonneg hk q
  have c := mul_nonneg hk (mul_nonneg p q)
  grind only

theorem frame_div_nonnegative (a b : R) (ha : 0≤a) (hb : 0<b) : 0≤a/b := by
  have J := mul_nonneg ha (le_of_lt (inverse_positive_of_positive _ hb))
  grind only

/-- For the complete index of unit-frame rows, mixed and Gram scores are
controlled by their exact owner-pair deficits. Distinct rows of a common
component contribute zero. -/
theorem assembled_centroid_frame_sharp_budgets {m d : Nat}
    {V : Fin m→Fin d→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (hfull : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks)
    (X : Nat→Fin m→Fin d→R) (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (T : Nat→R) (K : R) (ht : ∀ t,0<T t)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K) :
    let Lr := centroid_row_labels (centroidBlocks C)
    ∃ (c : ∀ B : CentroidBlock m,Nat→Fin B.n→Fin B.n→R)
      (c0 : ∀ B : CentroidBlock m,Fin B.n→Fin B.n→R)
      (A G : R),0<A ∧ 0<G ∧
      (∀ B∈centroidBlocks C,∀ i j,RealConverges (fun t=>c B t i j) (c0 B i j)) ∧
      ∃ N,∀ t,N≤t→
        let e := fun i : Fin Lr.length=>centroidFrameRow X c t (Lr.get i)
        let z := fun (B : CentroidBlock m) j=>T t*B.center X t j
        let D := fun B D=>K-dot (z B) (z D)
        (∀ i,dot (e i) (e i)=1) ∧
        (∀ i B,B∈centroidBlocks C→(Lr.get i).1=B→dot (e i) (z B)=0) ∧
        (∀ i j,(Lr.get i).1=(Lr.get j).1→i≠j→dot (e i) (e j)=0) ∧
        (∀ i B,B∈centroidBlocks C→(Lr.get i).1≠B→
          realAbs (dot (e i) (z B))≤(A/T t)*D (Lr.get i).1 B) ∧
        (∀ i j,(Lr.get i).1≠(Lr.get j).1→
          realAbs (dot (e i) (e j))≤(G/(T t*T t))*D (Lr.get i).1 (Lr.get j).1) := by
  intro Lr
  obtain ⟨c,c0,hc,M,mp,J,H⟩ := all_centroid_unit_frames_common_tail C X hX
  obtain ⟨τ,τp,N,P⟩ := singular_pair_affine_frame_budget C hfull reg ho X hX T K cap
  let A := M/τ
  let G := 2*M*M/τ
  have ap : 0<A := by
    have J := AwgnFieldToolkit.mul_pos mp (inverse_positive_of_positive _ τp)
    dsimp [A]
    grind only
  have gp : 0<G := by
    dsimp [G]
    have P := AwgnFieldToolkit.mul_pos (AwgnFieldToolkit.mul_pos (show (0:R)<2 by grind) mp) mp
    have J := AwgnFieldToolkit.mul_pos P (inverse_positive_of_positive _ τp)
    grind only
  have member (i : Fin Lr.length) : (Lr.get i).1∈centroidBlocks C :=
    (centroid_row_labels_mem_iff _ _).mp (Lr.get_mem i)
  have hn : Lr.Nodup := centroid_row_labels_nodup _
    (centroid_list_nodup_of_origins _ (singular_only_centroid_sites_nodup C reg hfull))
  refine ⟨c,c0,A,G,ap,gp,hc,J+N,fun t jt=>?_⟩
  dsimp only
  let s := T t
  have hst : 0<s := ht t
  have sqp : 0<s*s := AwgnFieldToolkit.mul_pos hst hst
  let z := fun (B : CentroidBlock m) j=>s*B.center X t j
  let E := fun B D=>K-dot (z B) (z D)
  let e := fun i : Fin Lr.length=>centroidFrameRow X c t (Lr.get i)
  have ee (i : Fin Lr.length) : e i =
      coordinates (affineDifferences ((Lr.get i).1.points X t)) (c (Lr.get i).1 t (Lr.get i).2) := rfl
  have eq B D : K-(s*s)*dot (B.center X t) (D.center X t)=E B D := by
    unfold E z
    rw [dot_scale_left_real,dot_scale_right_real]
    grind only
  have cf (i : Fin Lr.length) := (H t (by omega) _ (member i)).1 (Lr.get i).2
  refine ⟨fun i=>(cf i).2.1,?_,?_,?_,?_⟩
  · intro i B _ q
    subst B
    change dot (e i) (z (Lr.get i).1)=0
    unfold z
    have zero : dot (e i) ((Lr.get i).1.center X t)=0 := (cf i).2.2
    rw [dot_scale_right_real,zero,AwgnFieldToolkit.mul_zero]
  · intro i j sa ne
    exact centroid_frame_same_owner_orthogonality X c t _ _ sa
      (fun E=>ne (nodup_list_get_inj hn i j E)) (H t (by omega) _ (member i)).2
  · intro i B bm ne
    let I := Lr.get i
    let u : Fin B.n→R := fun _=>0
    have Q := P t (by omega) I.1 (member i) B bm ne (c I.1 t I.2) u
    change 0≤K-(s*s)*dot (I.1.center X t) (B.center X t) ∧
      realAbs ((s*s)*dot (e i) (B.center X t))≤coordSize (c I.1 t I.2)*
        ((K-(s*s)*dot (I.1.center X t) (B.center X t))/τ) ∧ _ at Q
    rw [eq] at Q
    have nonneg : 0≤E I.1 B/τ := frame_div_nonnegative _ _ Q.1 τp
    have Bnd := AwgnFieldToolkit.le_trans Q.2.1 (mul_le_mul_of_nonneg_right (cf i).1 nonneg)
    have rhs : M*(E I.1 B/τ)=A*E I.1 B := by dsimp [A];grind only
    have lhs : (s*s)*dot (e i) (B.center X t)=s*dot (e i) (z B) := by
      unfold z
      rw [dot_scale_right_real]
      grind only
    rw [lhs,rhs] at Bnd
    have F := abs_bound_from_positive_scale _ _ _ hst Bnd
    have RR : A*E I.1 B/s=(A/s)*E I.1 B := by grind only
    rwa [RR] at F
  · intro i j ne
    let I := Lr.get i
    let D := Lr.get j
    have Q := P t (by omega) I.1 (member i) D.1 (member j) ne (c I.1 t I.2) (c D.1 t D.2)
    change 0≤K-(s*s)*dot (I.1.center X t) (D.1.center X t) ∧ _ ∧
      realAbs ((s*s)*dot (e i) (e j))≤coordSize (c I.1 t I.2)*coordSize (c D.1 t D.2)*
        (2*((K-(s*s)*dot (I.1.center X t) (D.1.center X t))/τ)) at Q
    rw [eq] at Q
    have nn := coord_size_nonnegative (c D.1 t D.2)
    have cs := AwgnFieldToolkit.le_trans (mul_le_mul_of_nonneg_right (cf i).1 nn)
      (mul_le_mul_of_nonneg_left (cf j).1 (le_of_lt mp))
    have nn' := frame_div_nonnegative _ _ Q.1 τp
    have Bnd := AwgnFieldToolkit.le_trans Q.2.2
      (mul_le_mul_of_nonneg_right cs (mul_nonneg (show (0:R)≤2 by grind) nn'))
    have rhs : M*M*(2*(E I.1 D.1/τ))=G*E I.1 D.1 := by dsimp [G];grind only
    rw [rhs] at Bnd
    have F := abs_bound_from_positive_scale _ _ _ sqp Bnd
    have RR : G*E I.1 D.1/(s*s)=(G/(s*s))*E I.1 D.1 := by grind only
    rwa [RR] at F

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
