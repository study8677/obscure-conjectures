import AWGNDependentPairRelation
import AWGNTriangleReferenceGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent codeGram Walk walk_append walk_reverse joinVectors)

theorem fin_three_exhaustive (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  by_cases a : i.val=0
  · exact Or.inl (Fin.ext a)
  by_cases b : i.val=1
  · exact Or.inr (Or.inl (Fin.ext b))
  exact Or.inr (Or.inr (Fin.ext (by omega)))

theorem three_distinct_fin_three_permutation (a b c : Fin 3)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ∃ p q : Fin 3→Fin 3,
      p 0=a ∧ p 1=b ∧ p 2=c ∧ (∀ i,q (p i)=i) ∧ (∀ i,p (q i)=i) := by
  classical
  let p : Fin 3→Fin 3 := Fin.cases a (Fin.cases b (fun _=>c))
  have sur i : ∃ j,p j=i := by
    by_cases ha : i=a
    · exact ⟨0,ha.symm⟩
    by_cases hb : i=b
    · exact ⟨1,hb.symm⟩
    have neA := fun E : i.val=a.val=>ha (Fin.ext E)
    have neB := fun E : i.val=b.val=>hb (Fin.ext E)
    have neAB := fun E : a.val=b.val=>ab (Fin.ext E)
    have neAC := fun E : a.val=c.val=>ac (Fin.ext E)
    have neBC := fun E : b.val=c.val=>bc (Fin.ext E)
    refine ⟨2,?_⟩
    change c=i
    exact Fin.ext (by omega)
  let q := fun i=>Classical.choose (sur i)
  have hq i := Classical.choose_spec (sur i)
  have inj i j (H : p i=p j) : i=j := by
    rcases fin_three_exhaustive i with rfl|rfl|rfl <;> rcases fin_three_exhaustive j with rfl|rfl|rfl
    all_goals first | rfl | exact False.elim (ab H) | exact False.elim (ac H) |
      exact False.elim (bc H) | exact False.elim (ab H.symm) |
      exact False.elim (ac H.symm) | exact False.elim (bc H.symm)
  exact ⟨p,q,rfl,rfl,rfl,fun i=>inj _ _ (hq (p i)),hq⟩

theorem disconnected_dependent_three_is_pair_plus_singleton {d : Nat}
    (v : Fin 3→Fin d→R) (pos : ∀ i,0<dot (v i) (v i))
    (off : ∀ i j,i≠j→dot (v i) (v j)≤0) (dep : ¬CoordinateIndependent v)
    (disc : ¬(∀ i j,Walk (codeGram v) i j)) :
    ∃ p q : Fin 3→Fin 3, (∀ i,q (p i)=i) ∧ (∀ i,p (q i)=i) ∧
      dot (v (p 1)) (v (p 0))<0 ∧
      (∃ a b : R,0<a ∧ 0<b ∧ ∀ j,a*v (p 0) j+b*v (p 1) j=0) ∧
      dot (v (p 0)) (v (p 2))=0 ∧ dot (v (p 1)) (v (p 2))=0 := by
  classical
  have edge : ∃ a b : Fin 3,a≠b ∧ dot (v a) (v b)<0 := by
    apply Classical.byContradiction
    intro H
    apply dep
    apply AwgnFieldProjection.orthogonal_independent v
    · intro i
      have P := pos i
      grind only
    · intro i j ij
      have h := off i j ij
      by_cases E : dot (v i) (v j)=0
      · exact E
      · exact False.elim (H ⟨i,j,ij,by grind only⟩)
  obtain ⟨a,b,ab,abNeg⟩ := edge
  have abV : a.val≠b.val := fun e=>ab (Fin.ext e)
  let c : Fin 3 := ⟨3-a.val-b.val,by omega⟩
  have ac : a≠c := by intro z;have h:=congrArg Fin.val z;dsimp [c] at h;omega
  have bc : b≠c := by intro z;have h:=congrArg Fin.val z;dsimp [c] at h;omega
  obtain ⟨p,q,p0,p1,p2,hp,hq⟩ := three_distinct_fin_three_permutation a b c ab ac bc
  have all i : i=a ∨ i=b ∨ i=c := by
    rcases fin_three_exhaustive (q i) with Q|Q|Q
    · exact Or.inl ((hq i).symm.trans ((congrArg p Q).trans p0))
    · exact Or.inr (Or.inl ((hq i).symm.trans ((congrArg p Q).trans p1)))
    · exact Or.inr (Or.inr ((hq i).symm.trans ((congrArg p Q).trans p2)))
  have walkAB : Walk (codeGram v) a b := Walk.step Walk.zero ab abNeg
  have symm i j (h : Walk (codeGram v) i j) : Walk (codeGram v) j i :=
    walk_reverse _ (fun i j=>dot_comm _ _) h
  have ac0 : dot (v a) (v c)=0 := by
    have K := off a c ac
    by_cases E : dot (v a) (v c)=0
    · exact E
    · exfalso
      apply disc
      have C : Walk (codeGram v) a c := Walk.step Walk.zero ac (by change dot (v a) (v c)<0;grind only)
      have root i : Walk (codeGram v) a i := by
        rcases all i with rfl|rfl|rfl
        · exact Walk.zero
        · exact walkAB
        · exact C
      exact fun i j=>walk_append _ (symm _ _ (root i)) (root j)
  have bc0 : dot (v b) (v c)=0 := by
    have K := off b c bc
    by_cases E : dot (v b) (v c)=0
    · exact E
    · exfalso
      apply disc
      have C : Walk (codeGram v) b c := Walk.step Walk.zero bc (by change dot (v b) (v c)<0;grind only)
      have root i : Walk (codeGram v) a i := by
        rcases all i with rfl|rfl|rfl
        · exact Walk.zero
        · exact walkAB
        · exact walk_append _ walkAB C
      exact fun i j=>walk_append _ (symm _ _ (root i)) (root j)
  let Y : Fin 2→Fin d→R := Fin.cases (v a) (fun _=>v b)
  have dy : ¬CoordinateIndependent Y := by
    intro H
    have J := AwgnFieldProjection.independent_orthogonal_join Y (fun _ : Fin 1=>v c) H
      (one_row_independent_of_positive _ (pos c)) (fun i _=>Fin.cases ac0 (fun _=>bc0) i)
    have W : (fun i=>v (p i))=joinVectors Y (fun _ : Fin 1=>v c) := by
      funext i
      rcases fin_three_exhaustive i with rfl|rfl|rfl
      · rw [p0];rfl
      · rw [p1];rfl
      · rw [p2];rfl
    rw [←W] at J
    have I := coordinate_independent_reindex (fun i=>v (p i)) q p hq hp J
    have eq : (fun i=>v (p (q i)))=v := by funext i;rw [hq]
    rw [eq] at I
    exact dep I
  obtain ⟨neg,ratio⟩ := dependent_nonacute_two_rays Y (fun i=>Fin.cases (pos a) (fun _=>pos b) i)
    (by change dot (v b) (v a)≤0;rw [dot_comm];exact off a b ab) dy
  exact ⟨p,q,hp,hq,by rw [p0,p1];exact neg,by rw [p0,p1];exact ratio,
    by rwa [p0,p2],by rwa [p1,p2]⟩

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
