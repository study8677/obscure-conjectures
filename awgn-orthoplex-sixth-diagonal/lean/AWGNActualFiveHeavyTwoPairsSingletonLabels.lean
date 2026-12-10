import AWGNSixthOnlyTwoPairsSingleton
import AWGNIndexedTwoSingularPairs
import AWGNLabelledTwoRayOppositeGeometry
import AWGNActualFourHeavyUnitGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm OriginData VectorBlock IndexedRank CoordinateIndependent orthogBlocks)

private theorem cast_origins_flat {m d : Nat} {V : Fin m→Fin d→R} {P Q : List (VectorBlock R d)}
    (e : P=Q) (O : OriginData V P) : (e ▸ O : OriginData V Q).flatten=O.flatten := by cases e;rfl

set_option maxHeartbeats 3600000 in
theorem indexed_two_pairs_singleton_labels {m d : Nat} {V : Fin m→Fin d→R}
    {L : List (VectorBlock R d)} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (H : L.Pairwise orthogBlocks)
    (A B D : VectorBlock R d) (rs : C.regularBlocks=[D]) (ss : C.singularBlocks=[A,B])
    (ar : A.count=2) (br : B.count=2) (dr : D.count=1) :
    ∃ p q : Fin 2→Fin m,∃ s : Fin m,
      (∀ i j,p i=p j→i=j) ∧ (∀ i j,q i=q j→i=j) ∧ (∀ i j,q i≠p j) ∧
      (∀ i,s≠p i) ∧ (∀ i,s≠q i) ∧ (∀ i,i=s ∨ (∃ j,i=p j) ∨ ∃ j,i=q j) ∧
      (¬CoordinateIndependent (fun i=>V (p i))) ∧ (¬CoordinateIndependent (fun i=>V (q i))) ∧
      (∀ i j,dot (V (p i)) (V (q j))=0) ∧ (∀ i,dot (V (p i)) (V s)=0) ∧
      ∀ i,dot (V (q i)) (V s)=0 := by
  obtain ⟨perm,orth,_,sing⟩ := indexed_rank_whole_geometry C H
  let Rg : OriginData V [D] := rs ▸ C.regularOrigins
  let Sg : OriginData V [A,B] := ss ▸ C.singularOrigins
  have flat : (Rg.flatten++Sg.flatten).Perm (List.finRange m) := by
    dsimp only [Rg,Sg]
    rw [cast_origins_flat,cast_origins_flat]
    exact perm.symm.trans full
  have orth' : ([D,A,B] : List (VectorBlock R d)).Pairwise orthogBlocks := by
    rwa [rs,ss] at orth
  have DA : orthogBlocks D A := (List.pairwise_cons.mp orth').1 _ (by simp)
  have DB : orthogBlocks D B := (List.pairwise_cons.mp orth').1 _ (by simp)
  have AB : orthogBlocks A B := (List.pairwise_cons.mp (List.pairwise_cons.mp orth').2).1 _ (by simp)
  have AD : ¬CoordinateIndependent A.vector := sing A (by rw [ss];simp)
  have BD : ¬CoordinateIndependent B.vector := sing B (by rw [ss];simp)
  clear_value Rg Sg
  cases Rg with
  | cons r0 rh Rtail =>
    cases Rtail
    cases Sg with
    | cons p0 ph Stail =>
      cases Stail with
      | cons q0 qh Qtail =>
        cases Qtail
        let p := fun i : Fin 2=>p0 (Fin.cast ar.symm i)
        let q := fun i : Fin 2=>q0 (Fin.cast br.symm i)
        let s := r0 (Fin.cast dr.symm (0:Fin 1))
        have flat' : (([s] ++ List.ofFn p) ++ List.ofFn q).Perm (List.finRange m) := by
          change (List.ofFn r0++[] ++ (List.ofFn p0++(List.ofFn q0++[]))).Perm _ at flat
          rw [ofFn_fin_cast ar.symm p0,ofFn_fin_cast br.symm q0]
          have rr : [s]=List.ofFn r0 := by
            rw [←ofFn_fin_cast dr.symm r0]
            simp [s,List.ofFn_succ]
          rw [rr,List.append_assoc]
          simpa only [List.append_nil] using flat
        obtain ⟨nsp,nq,dpq⟩ := List.nodup_append.mp (flat'.symm.nodup (List.nodup_finRange m))
        obtain ⟨_,np,dsp⟩ := List.nodup_append.mp nsp
        have pm i : p i∈List.ofFn p := List.mem_ofFn.mpr ⟨i,rfl⟩
        have qm i : q i∈List.ofFn q := List.mem_ofFn.mpr ⟨i,rfl⟩
        have sm : s∈([s]++List.ofFn p) := List.mem_append_left _ (by simp)
        have cc i : i=s ∨ (∃ j,i=p j) ∨ ∃ j,i=q j := by
          have M := flat'.mem_iff.mpr (List.mem_finRange i)
          rcases List.mem_append.mp M with M|M
          · rcases List.mem_append.mp M with M|M
            · left;simpa only [List.mem_singleton] using M
            · exact Or.inr (Or.inl (by obtain ⟨j,h⟩:=List.mem_ofFn.mp M;exact ⟨j,h.symm⟩))
          · exact Or.inr (Or.inr (by obtain ⟨j,h⟩:=List.mem_ofFn.mp M;exact ⟨j,h.symm⟩))
        have pE i : A.vector (Fin.cast ar.symm i)=V (p i) := ph _
        have qE i : B.vector (Fin.cast br.symm i)=V (q i) := qh _
        have sE : D.vector (Fin.cast dr.symm (0:Fin 1))=V s := rh _
        have dep (E : VectorBlock R d) (er : E.count=2) (J : Fin 2→Fin m)
            (he : ∀ i,E.vector (Fin.cast er.symm i)=V (J i)) (ed : ¬CoordinateIndependent E.vector) :
            ¬CoordinateIndependent (fun i=>V (J i)) := by
          intro I
          apply ed
          have X := independent_rows_cast er (fun i=>V (J i)) I
          have Y : (fun i=>V (J (Fin.cast er i)))=E.vector := by
            funext i
            simpa only [Fin.cast_cast,Fin.cast_refl,id] using (he (Fin.cast er i)).symm
          rwa [Y] at X
        exact ⟨p,q,s,injective_ofFn_nodup p np,injective_ofFn_nodup q nq,
          fun i j=>Ne.symm (dpq _ (List.mem_append_right _ (pm j)) _ (qm i)),
          fun i=>dsp _ (by simp) _ (pm i),fun i=>dpq _ sm _ (qm i),cc,
          dep A ar p pE AD,dep B br q qE BD,
          fun i j=>by rw [←pE,←qE];exact AB _ _,
          fun i=>by rw [dot_comm,←pE,←sE];exact DA _ _,
          fun i=>by rw [dot_comm,←qE,←sE];exact DB _ _⟩

set_option maxHeartbeats 3700000 in
theorem actual_five_heavy_two_pairs_singleton_labels {m d : Nat}
    (H : List (CentroidBlock m)) (Hn : H.Nodup) (v : CentroidBlock m→Fin d→R)
    (y : Fin H.length→Fin 3→R) (u : Fin H.length→R) (up : ∀ i,0<u i)
    (gram : ∀ i j,dot (v (H.get i)) (v (H.get j))=dot (y i) (y j))
    (unit : ∀ i,dot (fun j=>y i j/u i) (fun j=>y i j/u i)=1)
    (nonac : ∀ i j,i≠j→dot (fun k=>y i k/u i) (fun k=>y j k/u j)≤0)
    {L : List (VectorBlock R 3)} {O : OriginData (fun i j=>y i j/u i) L}
    (C : IndexedRank (fun i j=>y i j/u i) O)
    (full : O.flatten.Perm (List.finRange H.length)) (orth : L.Pairwise orthogBlocks)
    (shape : TwoPairsSingletonNormalShape C) :
    ∃ A B : Fin 2→CentroidBlock m,∃ S : CentroidBlock m,
      (∀ i,A i∈H) ∧ (∀ i,B i∈H) ∧ S∈H ∧
      (∀ i j,B i≠A j) ∧ (∀ i,S≠A i) ∧ (∀ i,S≠B i) ∧
      (∀ D∈H,D=S ∨ (∃ i,D=A i) ∨ ∃ i,D=B i) ∧
      dot (v (A 0)) (v (B 0))=0 ∧ dot (v (A 0)) (v S)=0 ∧ dot (v (B 0)) (v S)=0 ∧
      ∃ cA cB : R,0<cA ∧ 0<cB ∧
      (∀ j,v (A 1) j= -(cA*v (A 0) j)) ∧ (∀ j,v (B 1) j= -(cB*v (B 0) j)) := by
  obtain ⟨_,_,E,F,G,ef,e2,f2,eg,g1⟩ := shape
  obtain ⟨p,q,s,pi,qi,qp,sp,sq,all,dp,dq,pq,ps,qs⟩ :=
    indexed_two_pairs_singleton_labels C full orth E F G eg ef e2 f2 g1
  let A := fun i=>H.get (p i)
  let B := fun i=>H.get (q i)
  let S := H.get s
  let Y := fun i j=>y i j/u i
  have sc i : (fun j=>u i*Y i j)=y i := by
    funext j
    have D := AwgnFieldToolkit.div_mul_cancel (a:=y i j) (show u i≠0 by have J:=up i;grind only)
    dsimp [Y]
    grind only
  have g i j : dot (v (H.get i)) (v (H.get j))=(u i*u j)*dot (Y i) (Y j) := by
    rw [gram,←sc i,←sc j,dot_scale_left_real,dot_scale_right_real]
    grind only
  obtain ⟨_,ca,cap,ra⟩ := labelled_two_ray_opposite_geometry (fun i=>v (A i)) (fun i=>Y (p i)) (fun i=>u (p i))
    (fun i=>up _) (fun i j=>g _ _) (fun i=>unit _) (nonac _ _ (fun E=>by have Q:=pi _ _ E;omega)) dp
  obtain ⟨_,cb,cbp,rb⟩ := labelled_two_ray_opposite_geometry (fun i=>v (B i)) (fun i=>Y (q i)) (fun i=>u (q i))
    (fun i=>up _) (fun i j=>g _ _) (fun i=>unit _) (nonac _ _ (fun E=>by have Q:=qi _ _ E;omega)) dq
  have cover D (dm : D∈H) : D=S ∨ (∃ i,D=A i) ∨ ∃ i,D=B i := by
    obtain ⟨i,hi⟩ := List.get_of_mem dm
    rcases all i with h|⟨j,h⟩|⟨j,h⟩ <;> rw [h] at hi
    · exact Or.inl hi.symm
    · exact Or.inr (Or.inl ⟨j,hi.symm⟩)
    · exact Or.inr (Or.inr ⟨j,hi.symm⟩)
  refine ⟨A,B,S,fun i=>H.get_mem _,fun i=>H.get_mem _,H.get_mem _,?_,?_,?_,cover,?_,?_,?_,ca,cb,cap,cbp,ra,rb⟩
  · exact fun i j h=>qp i j (nodup_list_get_inj Hn _ _ h)
  · exact fun i h=>sp i (nodup_list_get_inj Hn _ _ h)
  · exact fun i h=>sq i (nodup_list_get_inj Hn _ _ h)
  · change dot (v (H.get (p 0))) (v (H.get (q 0)))=0
    rw [g,pq,AwgnFieldToolkit.mul_zero]
  · change dot (v (H.get (p 0))) (v (H.get s))=0
    rw [g,ps,AwgnFieldToolkit.mul_zero]
  · change dot (v (H.get (q 0))) (v (H.get s))=0
    rw [g,qs,AwgnFieldToolkit.mul_zero]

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
