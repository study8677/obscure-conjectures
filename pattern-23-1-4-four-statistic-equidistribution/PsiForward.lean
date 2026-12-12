import PsiStatistics
import CrossingMinimum

namespace PoweredCatalan.CallanGrowth
open PoweredCatalan.Crossing

structure PsiSpec (p : List Nat) (T : Forest) : Prop where
  callan : IsCallan p.length T
  degrees : T.len = (rightMins p).length
  path : p≠[] → (0::T.rpath).map Nat.succ=revLeftMins p
  leaves : p≠[] → T.leaves.Perm (((ascentTops p).map (fun x=>x-1))++[p.length])

theorem unfold_psiFuel (n : Nat) (p : List Nat) (non : p≠[]) :
    psiFuel (n+1) p =
      let (L,R):=sourceSplit p
      sourceAttach L p.length
        (upperForest R (theta R.length (psiFuel n (standard R))))
        (psiFuel n (standard L)) := by
  cases p with
  | nil => contradiction
  | cons x t => rfl

theorem psiFuel_spec (n : Nat) (p : List Nat)
    (fuel : p.length≤n) (norm : PermWord p) (avoid : ¬Occurs p) :
    PsiSpec p (psiFuel n p) := by
  induction n generalizing p with
  | zero =>
    have ep : p=[] := List.length_eq_zero_iff.mp (by omega)
    subst p
    exact ⟨history_callan .empty,rfl,fun h=>False.elim (h rfl),fun h=>False.elim (h rfl)⟩
  | succ n ih =>
    by_cases ep : p=[]
    · subst p
      exact ⟨history_callan .empty,rfl,fun h=>False.elim (h rfl),fun h=>False.elim (h rfl)⟩
    · have pn : 0<p.length := by
        cases p with
        | nil => contradiction
        | cons x t => simp
      let L := (sourceSplit p).1
      let R := (sourceSplit p).2
      have eqP : p=L++1::R := sourceSplit_eq p (permWord_one norm pn)
      have np : PermWord (L++1::R) := eqP ▸ norm
      have av : ¬Occurs (L++1::R) := eqP ▸ avoid
      have nb := split_nodup L R np
      have posL : ∀ x∈L,1<x :=
        fun x hx => (split_bounds L R np x (List.mem_append.mpr (Or.inl hx))).1
      have posR : ∀ x∈R,1<x :=
        fun x hx => (split_bounds L R np x (List.mem_append.mpr (Or.inr hx))).1
      have pin (A : List Nat) (pA : ∀ x∈A,1<x) : ∀ i, i<A.length → 1<atD A i := by
        intro i hi
        have he : atD A i=A[i] := by simp [atD,List.getElem?_eq_getElem hi]
        rw [he]
        exact pA _ (List.getElem_mem hi)
      have parts : ¬ (Occurs L ∨ Occurs R ∨ Crosses L R) :=
        fun he => av ((occurs_split_min 1 L R (pin L posL) (pin R posR)).mpr he)
      have al : ¬Occurs L := fun he => parts (Or.inl he)
      have ar : ¬Occurs R := fun he => parts (Or.inr (Or.inl he))
      have nod : (L++R).Nodup := by
        have nt := (List.nodup_append.mp (permWord_nodup np)).2.2
        exact List.nodup_append.mpr ⟨nb.1,nb.2,
          fun a ha b hb => nt a ha b (List.mem_cons_of_mem _ hb)⟩
      have cb := crossBound_of_not_crosses L R (fun e=>parts (Or.inr (Or.inr e))) nod
      have hlen : L.length+R.length+1=p.length := by rw [eqP]; simp; omega
      have stLen (w : List Nat) : (standard w).length=w.length := by simp [standard_ranks]
      have vl := ih (standard L) (by rw [stLen]; omega)
        (permWord_standard L nb.1) (fun e => al ((occurs_standard L).mp e))
      have vr := ih (standard R) (by rw [stLen]; omega)
        (permWord_standard R nb.2) (fun e => ar ((occurs_standard R).mp e))
      let V := psiFuel n (standard L)
      let T := psiFuel n (standard R)
      let U := theta R.length T
      have hV : IsCallan L.length V := by simpa only [stLen] using vl.callan
      have hT : IsCallan R.length T := by simpa only [stLen] using vr.callan
      have hU := (theta_structure R.length T hT).1
      have lV : L≠[] → V.leaves.Perm
          (((ascentTops (standard L)).map (fun x=>x-1))++[L.length]) := by
        intro k
        have hS : standard L≠[] := by
          intro hE
          have he := stLen L
          rw [hE] at he
          exact k (List.length_eq_zero_iff.mp he.symm)
        simpa only [stLen] using vl.leaves hS
      have lT : R≠[] → T.leaves.Perm
          (((ascentTops (standard R)).map (fun x=>x-1))++[R.length]) := by
        intro k
        have hS : standard R≠[] := by
          intro hE
          have he := stLen R
          rw [hE] at he
          exact k (List.length_eq_zero_iff.mp he.symm)
        simpa only [stLen] using vr.leaves hS
      have hpath (w : List Nat) (W : Forest) (t : PsiSpec (standard w) W) :
          w≠[] → (0::W.rpath).map Nat.succ=revLeftMins (standard w) := by
        intro hw
        apply t.path
        intro e
        have hl := stLen w
        rw [e] at hl
        exact hw (List.length_eq_zero_iff.mp hl.symm)
      have unfold0 : psiFuel (n+1) p=sourceAttach L p.length (upperForest R U) V := by
        rw [unfold_psiFuel n p ep]
      rw [unfold0]
      refine ⟨?_,?_,?_,?_⟩
      · exact sourceAttach_valid L R p.length U V (congrArg List.length eqP.symm) np cb hU hV lV
      · rw [sourceAttach_eq L _ _ _ hV,Forest.len_app,Forest.len]
        change (upperForest R U).len+(0+1)=(rightMins p).length
        rw [upperForest,Forest.relabel_len]
        have hu := (theta_structure R.length T hT).2.1
        change U.len=T.len at hu
        rw [hu]
        have de : T.len=(rightMins (standard R)).length := vr.degrees
        rw [de,standard_ranks,rightMins_relabel _ _ (fun a ha b hb=>rank_lt R a b ha hb),
          List.length_map,eqP,rightMins_split L R posL posR,List.length_cons]
      · intro _
        rw [assembled_path L _ _ _ hV (fun x hx=>by have r:=posL x hx; omega) (hpath L V vl),
          eqP,revLeftMins_split L R posL posR]
      · intro _
        have hleaves := attach_full_leaves L R p.length U V hV
          (upper_theta_leaf_formula R T hT (hpath R T vr) lT) lV posL posR
        simpa only [← eqP] using hleaves

theorem psi_spec (p : List Nat) (norm : PermWord p) (avoid : ¬Occurs p) :
    PsiSpec p (psi p) :=
  psiFuel_spec p.length p (Nat.le_refl _) norm avoid

end PoweredCatalan.CallanGrowth
