import AWGNPlanarFiveGeometry
import AWGNOrthoplexPacking

namespace AwgnCompletion.PlanarAux
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum_succ finSum_zero_size)

def vec (p : Point) : Fin 2→R := fun i=>if i.val=0 then p.x else p.y

theorem vec_dot (p q : Point) : dot (vec p) (vec q)=score p q := by
  unfold dot score
  rw [finSum_succ]
  rw [finSum_succ]
  rw [finSum_zero_size]
  simp [vec,AwgnFieldToolkit.add_zero]

def skip5 (p : Fin 5) (i : Fin 4) : Fin 5 :=
  ⟨if i.val < p.val then i.val else i.val+1, by split <;> omega⟩

theorem skip5_avoids (p : Fin 5) (i : Fin 4) : skip5 p i≠p := by
  intro e
  have H := congrArg Fin.val e
  change (if i.val < p.val then i.val else i.val+1)=p.val at H
  split at H <;> omega

theorem skip5_inj (p : Fin 5) {i j : Fin 4} (e : skip5 p i=skip5 p j) : i=j := by
  have H := congrArg Fin.val e
  change (if i.val < p.val then i.val else i.val+1) =
    (if j.val < p.val then j.val else j.val+1) at H
  apply Fin.ext
  by_cases A : i.val<p.val <;> by_cases B : j.val<p.val <;> simp [A,B] at H <;> omega

abbrev Edge := { e : Fin 5 × Fin 5 // e.1<e.2 }

def mkEdge (i j : Fin 5) (h : i≠j) : Edge :=
  if e : i<j then ⟨(i,j),e⟩ else ⟨(j,i),by change j<i; omega⟩

theorem mkEdge_endpoint (i j : Fin 5) (h : i≠j) :
    ((mkEdge i j h).val.1=i ∧ (mkEdge i j h).val.2=j) ∨
      ((mkEdge i j h).val.1=j ∧ (mkEdge i j h).val.2=i) := by
  unfold mkEdge
  split <;> simp

def edgeScore (z : Fin 5→Point) (e : Edge) : R := score (z e.val.1) (z e.val.2)

theorem mkEdge_score (z : Fin 5→Point) {i j : Fin 5} (h : i≠j) :
    edgeScore z (mkEdge i j h)=score (z i) (z j) := by
  rcases mkEdge_endpoint i j h with H|H
  · unfold edgeScore; rw [H.1,H.2]
  · unfold edgeScore; rw [H.1,H.2,score_comm]

theorem some_positive_away (z : Fin 5→Point) (p : Fin 5) :
    ∃ e : Edge, e.val.1≠p ∧ e.val.2≠p ∧ 0≤edgeScore z e := by
  obtain ⟨i,j,ne,H⟩ := large_unit_code_has_nonnegative_pair (m:=4) (d:=2) (by decide)
    (fun i=>vec (z (skip5 p i)))
  rw [vec_dot] at H
  have n : skip5 p i≠skip5 p j := fun e=>ne (skip5_inj p e)
  refine ⟨mkEdge (skip5 p i) (skip5 p j) n,?_,?_,?_⟩
  · rcases mkEdge_endpoint _ _ n with J|J <;> rw [J.1] <;> apply skip5_avoids
  · rcases mkEdge_endpoint _ _ n with J|J <;> rw [J.2] <;> apply skip5_avoids
  · rwa [mkEdge_score]

theorem spare_vertex (a b c d : Fin 5) :
    ∃ r : Fin 5, r≠a ∧ r≠b ∧ r≠c ∧ r≠d := by
  classical
  by_cases h : ∃ r : Fin 5, r≠a ∧ r≠b ∧ r≠c ∧ r≠d
  · exact h
  · exfalso
    have H (r : Fin 5) : r=a ∨ r=b ∨ r=c ∨ r=d := by
      by_cases A : r=a
      · exact Or.inl A
      by_cases B : r=b
      · exact Or.inr (Or.inl B)
      by_cases C : r=c
      · exact Or.inr (Or.inr (Or.inl C))
      by_cases D : r=d
      · exact Or.inr (Or.inr (Or.inr D))
      exact False.elim (h ⟨r,A,B,C,D⟩)
    have H0 := H 0
    have H1 := H 1
    have H2 := H 2
    have H3 := H 3
    have H4 := H 4
    have n01 : (0:Fin 5)≠1 := by decide
    have n02 : (0:Fin 5)≠2 := by decide
    have n03 : (0:Fin 5)≠3 := by decide
    have n04 : (0:Fin 5)≠4 := by decide
    have n12 : (1:Fin 5)≠2 := by decide
    have n13 : (1:Fin 5)≠3 := by decide
    have n14 : (1:Fin 5)≠4 := by decide
    have n23 : (2:Fin 5)≠3 := by decide
    have n24 : (2:Fin 5)≠4 := by decide
    have n34 : (3:Fin 5)≠4 := by decide
    grind

/-- In the nontrivial case the two nonnegative edges are necessarily disjoint. -/
theorem positive_edge_case (z : Fin 5→Point) :
    (∃ e f g : Edge, e≠f ∧ e≠g ∧ f≠g ∧
          0≤edgeScore z e ∧ 0≤edgeScore z f ∧ 0≤edgeScore z g) ∨
    (∃ e f : Edge,
          (e.val.1≠f.val.1 ∧ e.val.1≠f.val.2 ∧ e.val.2≠f.val.1 ∧ e.val.2≠f.val.2) ∧
          0≤edgeScore z e ∧ 0≤edgeScore z f ∧
          ∀ g : Edge, g≠e → g≠f → edgeScore z g<0) := by
  classical
  by_cases H : ∃ e f g : Edge, e≠f ∧ e≠g ∧ f≠g ∧
          0≤edgeScore z e ∧ 0≤edgeScore z f ∧ 0≤edgeScore z g
  · exact Or.inl H
  · right
    obtain ⟨e,_,_,he⟩ := some_positive_away z 0
    obtain ⟨f,hf₁,hf₂,hf⟩ := some_positive_away z e.val.1
    have ef : e≠f := fun E=>hf₁ (congrArg (fun a : Edge=>a.val.1) E).symm
    have other (g : Edge) (ne : g≠e) (nf : g≠f) : edgeScore z g<0 := by
      by_cases G : 0≤edgeScore z g
      · exact False.elim (H ⟨e,f,g,ef,Ne.symm ne,Ne.symm nf,he,hf,G⟩)
      · grind
    have dis : e.val.2≠f.val.1 ∧ e.val.2≠f.val.2 := by
      obtain ⟨g,g₁,g₂,hg⟩ := some_positive_away z e.val.2
      have ge : g≠e := fun E=>g₂ (congrArg (fun a : Edge=>a.val.2) E)
      have eq : g=f := by
        by_cases E : g=f
        · exact E
        · have J := other g ge E
          grind
      subst g
      exact ⟨Ne.symm g₁,Ne.symm g₂⟩
    exact ⟨e,f,⟨Ne.symm hf₁,Ne.symm hf₂,dis.1,dis.2⟩,he,hf,other⟩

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
