import SwitchTargetExact

namespace PoweredCatalan.SwitchWords
open PoweredCatalan.CallanGrowth

theorem nodup_flatMap_disjoint {A B : Type} (F : A → List B) (l : List A)
    (nd : l.Nodup) (each : ∀ a∈l, (F a).Nodup)
    (cross : ∀ a∈l, ∀ b∈l, ∀ x∈F a, x∈F b → a=b) :
    (l.flatMap F).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ⟨no,nt⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨each a (by simp), ih nt (fun b hb=>each b (by simp [hb]))
      (fun b hb c hc x xb xc=>cross b (by simp [hb]) c (by simp [hc]) x xb xc), ?_⟩
    intro x hx y hy e
    subst y
    obtain ⟨b,hb,hx'⟩ := List.mem_flatMap.mp hy
    have he := cross a (by simp) b (by simp [hb]) x hx hx'
    exact no (he.symm ▸ hb)

theorem wrapped_recover (f : Forest) (b a : Nat) (_hab : a<b) (_hb : b≤f.len)
    (pos : ∀ x∈f.labels,0<x) : recoverForest (wrappedForest f b a)=some f := by
  unfold wrappedForest
  exact recover_addInternal _ _ _ pos

theorem wrapped_stamp (f : Forest) (b a : Nat) (_hab : a<b) (_hb : b≤f.len)
    (pos : ∀ x∈f.labels,0<x) : recoverStamp (wrappedForest f b a)=some (a,b) := by
  have h1 : 0<f.len-b+1 := by omega
  have h2 : b-1-a+(f.len-b+1)≤f.len := by omega
  have h3 := stamp_addInternal f _ _ h1 h2 pos
  change recoverStamp (wrappedForest f b a)=_ at h3
  have e1 : f.len-(b-1-a+(f.len-b+1))=a := by omega
  have e2 : f.len-(f.len-b+1)+1=b := by omega
  simpa [e1,e2] using h3

theorem concreteInterior_nodup (f : Forest) (pos : ∀ x∈f.labels,0<x) :
    (concreteInterior f).Nodup := by
  unfold concreteInterior
  apply nodup_flatMap_disjoint _ _ List.nodup_range
  · intro j hj
    have hJ := List.mem_range.mp hj
    apply nodup_map_on _ _ List.nodup_range
    intro a ha b hb eq
    have a0 := List.mem_range.mp ha
    have b0 := List.mem_range.mp hb
    have he := congrArg recoverStamp eq
    rw [wrapped_stamp f (j+1) a a0 (by omega) pos,
        wrapped_stamp f (j+1) b b0 (by omega) pos] at he
    exact (Prod.mk.inj (Option.some.inj he)).1
  · intro j hj j' hj' x hx hy
    have hJ := List.mem_range.mp hj
    have hJ' := List.mem_range.mp hj'
    obtain ⟨a,ha,hae⟩ := List.mem_map.mp hx
    obtain ⟨a',ha',he⟩ := List.mem_map.mp hy
    have hA := List.mem_range.mp ha
    have hA' := List.mem_range.mp ha'
    have he' := congrArg recoverStamp (hae.trans he.symm)
    rw [wrapped_stamp f (j+1) a hA (by omega) pos,
        wrapped_stamp f (j'+1) a' hA' (by omega) pos] at he'
    have eq := (Prod.mk.inj (Option.some.inj he')).2
    omega

theorem target_nodup (n : Nat) (C : Nat → Bool) : (targetForests n C).Nodup := by
  induction n generalizing C with
  | zero => simp [targetForests]
  | succ n ih =>
    by_cases hc : C 1=true
    · simp only [targetForests,hc,ite_true]
      apply nodup_map_on _ _ (ih _)
      intro a ha b hb he
      have eq := congrArg recoverForest he
      rw [recover_addLeaf,recover_addLeaf] at eq
      exact Option.some.inj eq
    · simp only [targetForests,hc]
      apply nodup_flatMap_disjoint _ _ (ih _)
      · intro a ha
        exact concreteInterior_nodup _ (labels_positive (target_valid n _ _ ha))
      · intro a ha b hb x hx hy
        obtain ⟨d,i,hib,hdb,e⟩ := (mem_concreteInterior a x).mp hx
        obtain ⟨d',i',hib',hdb',e'⟩ := (mem_concreteInterior b x).mp hy
        have eq := congrArg recoverForest (e.symm.trans e')
        rw [wrapped_recover _ _ _ hib hdb (labels_positive (target_valid n _ _ ha)),
          wrapped_recover _ _ _ hib' hdb' (labels_positive (target_valid n _ _ hb))] at eq
        exact Option.some.inj eq

end PoweredCatalan.SwitchWords
