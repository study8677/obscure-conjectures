import AWGNPlanarFiveGraph

namespace AwgnCompletion.PlanarAux
local notation "R" => RatCompletion

def Incident (e : Edge) (i : Fin 5) : Prop := i=e.val.1 ∨ i=e.val.2

theorem mkEdge_incident_ends {i j : Fin 5} (n : i≠j) :
    Incident (mkEdge i j n) i ∧ Incident (mkEdge i j n) j := by
  rcases mkEdge_endpoint i j n with h|h
  · exact ⟨Or.inl h.1.symm,Or.inr h.2.symm⟩
  · exact ⟨Or.inr h.2.symm,Or.inl h.1.symm⟩

theorem positive_disjoint_edges_no_shared {e f : Edge}
    (dis : e.val.1≠f.val.1 ∧ e.val.1≠f.val.2 ∧ e.val.2≠f.val.1 ∧ e.val.2≠f.val.2)
    {i j : Fin 5} (he : Incident e i) (hf : Incident f j) : i≠j := by
  rcases he with h|h <;> rcases hf with q|q <;> rw [h,q]
  · exact dis.1
  · exact dis.2.1
  · exact dis.2.2.1
  · exact dis.2.2.2

theorem planar_five_select (z : Fin 5→Point) :
    ∃ e f g : Edge, e≠f ∧ e≠g ∧ f≠g ∧
      0≤edgeScore z e+edgeScore z f+edgeScore z g := by
  rcases positive_edge_case z with P|P
  · obtain ⟨e,f,g,ef,eg,fg,he,hf,hg⟩ := P
    exact ⟨e,f,g,ef,eg,fg,by grind⟩
  · obtain ⟨e,f,dis,he,hf,other⟩ := P
    obtain ⟨r,ra,rb,rc,rd⟩ := spare_vertex e.val.1 e.val.2 f.val.1 f.val.2
    have re : ¬Incident e r := fun h=>h.elim ra rb
    have rf : ¬Incident f r := fun h=>h.elim rc rd
    have hr (j : Fin 5) (inc : Incident e j ∨ Incident f j) : score (z r) (z j)<0 := by
      have n : r≠j := by
        intro eq
        subst j
        exact inc.elim re rf
      have h := mkEdge_incident_ends n
      have ne : mkEdge r j n≠e := fun eq=>re (eq ▸ h.1)
      have nf : mkEdge r j n≠f := fun eq=>rf (eq ▸ h.1)
      have J := other _ ne nf
      rwa [mkEdge_score] at J
    have hab {i j : Fin 5} (ae : Incident e i) (bf : Incident f j) : score (z i) (z j)<0 := by
      have n := positive_disjoint_edges_no_shared dis ae bf
      have h := mkEdge_incident_ends n
      have ne : mkEdge i j n≠e := fun eq=>positive_disjoint_edges_no_shared dis (eq ▸ h.2) bf rfl
      have nf : mkEdge i j n≠f := fun eq=>positive_disjoint_edges_no_shared dis ae (eq ▸ h.1) rfl
      have J := other _ ne nf
      rwa [mkEdge_score] at J
    have reA : ∀ a : Point, (a=z e.val.1 ∨ a=z e.val.2)→score (z r) a<0 := by
      intro a h
      rcases h with h|h
      · rw [h]; exact hr _ (Or.inl (Or.inl rfl))
      · rw [h]; exact hr _ (Or.inl (Or.inr rfl))
    have rfB : ∀ b : Point, (b=z f.val.1 ∨ b=z f.val.2)→score (z r) b<0 := by
      intro b h
      rcases h with h|h
      · rw [h]; exact hr _ (Or.inr (Or.inl rfl))
      · rw [h]; exact hr _ (Or.inr (Or.inr rfl))
    have hAB : ∀ a b : Point, (a=z e.val.1 ∨ a=z e.val.2)→
        (b=z f.val.1 ∨ b=z f.val.2)→score a b<0 := by
      intro a b ha hb
      rcases ha with ha|ha <;> rcases hb with hb|hb <;> rw [ha,hb]
      · exact hab (Or.inl rfl) (Or.inl rfl)
      · exact hab (Or.inl rfl) (Or.inr rfl)
      · exact hab (Or.inr rfl) (Or.inl rfl)
      · exact hab (Or.inr rfl) (Or.inr rfl)
    obtain ⟨a,b,ha,hb,G⟩ := five_points_disjoint_pairs_geometry (z r) _ _ _ _ reA rfB hAB
    have ia : ∃ i, Incident e i ∧ a=z i := by
      rcases ha with h|h
      · exact ⟨e.val.1,Or.inl rfl,h⟩
      · exact ⟨e.val.2,Or.inr rfl,h⟩
    have jb : ∃ j, Incident f j ∧ b=z j := by
      rcases hb with h|h
      · exact ⟨f.val.1,Or.inl rfl,h⟩
      · exact ⟨f.val.2,Or.inr rfl,h⟩
    obtain ⟨i,ae,ai⟩ := ia
    obtain ⟨j,bf,bj⟩ := jb
    have n := positive_disjoint_edges_no_shared dis ae bf
    let g := mkEdge i j n
    have h := mkEdge_incident_ends n
    have ne : g≠e := fun eq=>positive_disjoint_edges_no_shared dis (eq ▸ h.2) bf rfl
    have nf : g≠f := fun eq=>positive_disjoint_edges_no_shared dis ae (eq ▸ h.1) rfl
    have ef : e≠f := fun eq=>dis.1 (congrArg (fun a : Edge=>a.val.1) eq)
    rw [ai,bj,←mkEdge_score z n] at G
    change 0≤edgeScore z e+edgeScore z f+2*edgeScore z g at G
    have J := other g ne nf
    exact ⟨e,f,g,ef,Ne.symm ne,Ne.symm nf,by grind⟩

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
