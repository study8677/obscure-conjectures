import AWGNActualFiveHeavyTwoPairsSingletonLabels
import AWGNEighthExteriorFiveSites
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm OriginData VectorBlock IndexedRank CoordinateIndependent orthogBlocks)

set_option maxHeartbeats 3700000 in
theorem eighth_five_heavy_two_pairs_singleton_labels {m d : Nat}
    (H : List (CentroidBlock m)) (Hn : H.Nodup) (v : CentroidBlock m→Fin d→R)
    (y : Fin H.length→Fin 4→R) (u : Fin H.length→R) (up : ∀ i,0<u i)
    (gram : ∀ i j,dot (v (H.get i)) (v (H.get j))=dot (y i) (y j))
    (unit : ∀ i,dot (fun j=>y i j/u i) (fun j=>y i j/u i)=1)
    (nonac : ∀ i j,i≠j→dot (fun k=>y i k/u i) (fun k=>y j k/u j)≤0)
    {L : List (VectorBlock R 4)} {O : OriginData (fun i j=>y i j/u i) L}
    (C : IndexedRank (fun i j=>y i j/u i) O)
    (full : O.flatten.Perm (List.finRange H.length)) (orth : L.Pairwise orthogBlocks)
    (E F G : VectorBlock R 4) (ef : C.singularBlocks=[E,F]) (e2 : E.count=2) (f2 : F.count=2)
    (eg : C.regularBlocks=[G]) (g1 : G.count=1) :
    ∃ A B : Fin 2→CentroidBlock m,∃ S : CentroidBlock m,
      (∀ i,A i∈H) ∧ (∀ i,B i∈H) ∧ S∈H ∧
      (∀ i j,A i=A j→i=j) ∧ (∀ i j,B i=B j→i=j) ∧
      (∀ i j,B i≠A j) ∧ (∀ i,S≠A i) ∧ (∀ i,S≠B i) ∧
      (∀ D∈H,D=S ∨ (∃ i,D=A i) ∨ ∃ i,D=B i) ∧
      dot (v (A 0)) (v (B 0))=0 ∧ dot (v (A 0)) (v S)=0 ∧ dot (v (B 0)) (v S)=0 ∧
      dot (v (A 1)) (v (A 0))<0 ∧ dot (v (B 1)) (v (B 0))<0 ∧
      ∃ cA cB : R,0<cA ∧ 0<cB ∧
      (∀ j,v (A 1) j= -(cA*v (A 0) j)) ∧ (∀ j,v (B 1) j= -(cB*v (B 0) j)) := by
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
  obtain ⟨oppA,ca,cap,ra⟩ := labelled_two_ray_opposite_geometry (fun i=>v (A i)) (fun i=>Y (p i)) (fun i=>u (p i))
    (fun i=>up _) (fun i j=>g _ _) (fun i=>unit _) (nonac _ _ (fun E=>by have Q:=pi _ _ E;omega)) dp
  obtain ⟨oppB,cb,cbp,rb⟩ := labelled_two_ray_opposite_geometry (fun i=>v (B i)) (fun i=>Y (q i)) (fun i=>u (q i))
    (fun i=>up _) (fun i j=>g _ _) (fun i=>unit _) (nonac _ _ (fun E=>by have Q:=qi _ _ E;omega)) dq
  have cover D (dm : D∈H) : D=S ∨ (∃ i,D=A i) ∨ ∃ i,D=B i := by
    obtain ⟨i,hi⟩ := List.get_of_mem dm
    rcases all i with h|⟨j,h⟩|⟨j,h⟩ <;> rw [h] at hi
    · exact Or.inl hi.symm
    · exact Or.inr (Or.inl ⟨j,hi.symm⟩)
    · exact Or.inr (Or.inr ⟨j,hi.symm⟩)
  refine ⟨A,B,S,fun i=>H.get_mem _,fun i=>H.get_mem _,H.get_mem _,?_,?_,?_,?_,?_,cover,?_,?_,?_,oppA,oppB,ca,cb,cap,cbp,ra,rb⟩
  · exact fun i j h=>pi i j (nodup_list_get_inj Hn _ _ h)
  · exact fun i j h=>qi i j (nodup_list_get_inj Hn _ _ h)
  · exact fun i j h=>qp i j (nodup_list_get_inj Hn _ _ h)
  · exact fun i h=>sp i (nodup_list_get_inj Hn _ _ h)
  · exact fun i h=>sq i (nodup_list_get_inj Hn _ _ h)
  · change dot (v (H.get (p 0))) (v (H.get (q 0)))=0
    rw [g,pq,AwgnFieldToolkit.mul_zero]
  · change dot (v (H.get (p 0))) (v (H.get s))=0
    rw [g,ps,AwgnFieldToolkit.mul_zero]
  · change dot (v (H.get (q 0))) (v (H.get s))=0
    rw [g,qs,AwgnFieldToolkit.mul_zero]

theorem exterior_sites_distinct_injective {X : Type} (A B : Fin 2→X) (D : X)
    (ai : ∀ i j,A i=A j→i=j) (bi : ∀ i j,B i=B j→i=j)
    (ba : ∀ i j,B i≠A j) (da : ∀ i,D≠A i) (db : ∀ i,D≠B i) :
    ∀ i j,exteriorSites A B D i=exteriorSites A B D j→i=j := by
  let P := fun i j=>exteriorSites A B D i=exteriorSites A B D j→i=j
  refine exterior_sites_cases (fun i=>∀ j,P i j) ?_ ?_ ?_
  · intro i
    refine exterior_sites_cases (P (exteriorSiteA i)) ?_ ?_ ?_
    · intro j h
      have E : A i=A j := by simpa only [exteriorSites_A] using h
      exact congrArg exteriorSiteA (ai _ _ E)
    · intro j h
      have E : A i=B j := by simpa only [exteriorSites_A,exteriorSites_B] using h
      exact False.elim (ba j i E.symm)
    · intro h
      have E : A i=D := by simpa only [exteriorSites_A,exteriorSites_D] using h
      exact False.elim (da i E.symm)
  · intro i
    refine exterior_sites_cases (P (exteriorSiteB i)) ?_ ?_ ?_
    · intro j h
      have E : B i=A j := by simpa only [exteriorSites_A,exteriorSites_B] using h
      exact False.elim (ba i j E)
    · intro j h
      have E : B i=B j := by simpa only [exteriorSites_B] using h
      exact congrArg exteriorSiteB (bi _ _ E)
    · intro h
      have E : B i=D := by simpa only [exteriorSites_B,exteriorSites_D] using h
      exact False.elim (db i E.symm)
  · refine exterior_sites_cases (P exteriorSiteD) ?_ ?_ (fun _=>rfl)
    · intro j h
      have E : D=A j := by simpa only [exteriorSites_A,exteriorSites_D] using h
      exact False.elim (da j E)
    · intro j h
      have E : D=B j := by simpa only [exteriorSites_B,exteriorSites_D] using h
      exact False.elim (db j E)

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
