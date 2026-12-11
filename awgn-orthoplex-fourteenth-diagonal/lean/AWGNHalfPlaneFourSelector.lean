import AWGNPlanarPolarBranches

namespace AwgnCompletion.PlanarAux
local notation "R" => RatCompletion

private theorem four_star_oriented :
    NoMixedOrientation ([(0,1),(0,2),(0,3)] : List (Fin 4×Fin 4)) := by
  unfold NoMixedOrientation
  decide

private theorem four_star_distinct :
    ∀ e∈([(0,1),(0,2),(0,3)] : List (Fin 4×Fin 4)),e.1≠e.2 := by
  intro e h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h <;> subst e <;> decide

theorem halfplane_four_selector (z : Fin 4→Point) (h : ∀ i,(z i).x≤0) :
    ∃ L : List (Fin 4×Fin 4), L.length=3 ∧ NoMixedOrientation L ∧
      (∀ e∈L,e.1≠e.2) ∧
      0≤(L.map (fun e=>score (z e.1) (z e.2))).foldr (·+·) 0 := by
  classical
  let u := fun i=>(z i).y
  let A := List.finRange 4
  have test (i j : Fin 4) : 0≤(z i).x*(z j).x := by
    have M := AwgnFieldToolkit.mul_nonneg (show 0≤-(z i).x by have p:=h i;grind)
      (show 0≤-(z j).x by have p:=h j;grind)
    grind
  suffices H : ∃ L : List (Fin 4×Fin 4), L.length=3 ∧ NoMixedOrientation L ∧
      (∀ e∈L,e.1≠e.2) ∧ 0≤pairScore u L by
    obtain ⟨L,len,dup,ne,hp⟩ := H
    refine ⟨L,len,dup,ne,?_⟩
    have e : (fun e : Fin 4×Fin 4=>score (z e.1) (z e.2))=
        (fun e=>(z e.1).x*(z e.2).x+u e.1*u e.2) := rfl
    rw [e]
    have v : ∀ L : List (Fin 4×Fin 4),pairScore u L ≤
        (L.map (fun e=>(z e.1).x*(z e.2).x+u e.1*u e.2)).foldr (·+·) 0 := by
      intro M
      induction M with
      | nil => exact AwgnFieldToolkit.le_refl
      | cons e M ih =>
        simp only [pairScore,List.map_cons,List.foldr_cons] at *
        have P := test e.1 e.2
        grind
    exact AwgnFieldToolkit.le_trans hp (v L)
  by_cases hA : ∃ i∈A,0≤u i
  · by_cases hB : ∃ i∈A,u i<0
    · obtain ⟨p,q,P,Q,perm,hP,hQ,_,_,cnt,mass⟩ := signed_nonempty_groups_selection u A hA hB
      let L := keptWithMaxima p q P Q
      have ND := perm.nodup (List.nodup_finRange 4)
      refine ⟨L,?_,kept_oriented_unique p q P Q ND,?_,mass⟩
      · change 2*L.length+(A.length-1)=(A.length-1)*(A.length-1) at cnt
        have E : A.length=4 := List.length_finRange
        rw [E] at cnt
        change 2*L.length+3=9 at cnt
        omega
      · intro e he
        dsimp [L,keptWithMaxima] at he
        obtain ⟨nP,nQ,dis⟩ := List.nodup_append.mp ND
        rcases List.mem_append.mp he with h|h
        · rcases List.mem_append.mp h with h|h
          · exact (within_pair_mem _ _ h).2.2 nP
          · exact (within_pair_mem _ _ h).2.2 nQ
        · obtain ⟨pE,qE⟩ := cart_pair_mem P Q e h
          exact dis _ (List.mem_cons_of_mem _ pE) _ (List.mem_cons_of_mem _ qE)
    · have U (i : Fin 4) : 0≤u i := by
        by_cases H : 0≤u i
        · exact H
        · exact False.elim (hB ⟨i,List.mem_finRange i,by grind⟩)
      let L : List (Fin 4×Fin 4) := [(0,1),(0,2),(0,3)]
      refine ⟨L,rfl,four_star_oriented,four_star_distinct,?_⟩
      have a := AwgnFieldToolkit.mul_nonneg (U 0) (U 1)
      have b := AwgnFieldToolkit.mul_nonneg (U 0) (U 2)
      have c := AwgnFieldToolkit.mul_nonneg (U 0) (U 3)
      simp only [pairScore,L,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil]
      grind
  · have U (i : Fin 4) : 0≤-u i := by
      by_cases H : 0≤u i
      · exact False.elim (hA ⟨i,List.mem_finRange i,H⟩)
      · grind
    let L : List (Fin 4×Fin 4) := [(0,1),(0,2),(0,3)]
    refine ⟨L,rfl,four_star_oriented,four_star_distinct,?_⟩
    have a := AwgnFieldToolkit.mul_nonneg (U 0) (U 1)
    have b := AwgnFieldToolkit.mul_nonneg (U 0) (U 2)
    have c := AwgnFieldToolkit.mul_nonneg (U 0) (U 3)
    simp only [pairScore,L,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil]
    grind

end AwgnCompletion.PlanarAux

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
