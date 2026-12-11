import AWGNOppositeNormalProjection

namespace AwgnCompletion.PlanarAux
local notation "R" => RatCompletion

theorem orthogonal_planar_pair_collinear (a r s : Point)
    (ha : 0<score a a) (hr : score a r=0) (hs : score a s=0) :
    perp r s=0 := by
  have E : score a a*perp r s=score a r*perp a s-perp a r*score a s := by
    unfold score perp
    grind
  rw [hr,hs] at E
  grind

theorem halfplane_color_middle_iff (a : Point) : halfPlaneColor a=1 ↔ a.y=0 := by
  have nt₀ : (0:Fin 3)≠1 := by decide
  have nt₂ : (2:Fin 3)≠1 := by decide
  by_cases h : a.y<0 <;> by_cases z : a.y=0 <;>
    simp [halfPlaneColor,h,z,nt₀,nt₂] <;> grind

theorem three_distinct_colors_have_middle (f : Fin 3→Fin 3)
    (ne : ∀ i j,i≠j→f i≠f j) : ∃ i,f i=1 := by
  have A : (f 0).val≠(f 1).val := fun e=>ne 0 1 (by decide) (Fin.ext e)
  have B : (f 0).val≠(f 2).val := fun e=>ne 0 2 (by decide) (Fin.ext e)
  have C : (f 1).val≠(f 2).val := fun e=>ne 1 2 (by decide) (Fin.ext e)
  have F₀ := (f 0).isLt
  have F₁ := (f 1).isLt
  have F₂ := (f 2).isLt
  have H : (f 0).val=1 ∨ (f 1).val=1 ∨ (f 2).val=1 := by omega
  rcases H with E|E|E
  · exact ⟨0,Fin.ext E⟩
  · exact ⟨1,Fin.ext E⟩
  · exact ⟨2,Fin.ext E⟩

/-- Among any four nonzero pairwise nonacute plane vectors, any chosen ray
has an opposite partner; the other two are an opposite pair on its polar line. -/
theorem four_nonacute_nonzero_are_cross (z : Fin 4→Point)
    (hpos : ∀ i,0<score (z i) (z i))
    (hneg : ∀ i j,i≠j→score (z i) (z j)≤0) :
    ∃ i j k : Fin 3,i≠j ∧ i≠k ∧ j≠k ∧
      OppositePlanarRays (z 0) (z i.succ) ∧
      OppositePlanarRays (z j.succ) (z k.succ) ∧
      score (z 0) (z j.succ)=0 ∧ score (z 0) (z k.succ)=0 := by
  let a := z 0
  let q := fun i : Fin 3=>directedPlane a (z i.succ)
  have hq i : (q i).x≤0 := hneg 0 i.succ (Fin.succ_ne_zero i).symm
  have hqp i : 0<score (q i) (q i) := by
    dsimp only [q]
    rw [directed_plane_score]
    exact AwgnFieldToolkit.mul_pos (hpos 0) (hpos _)
  have distinct i j (ne : i≠j) : halfPlaneColor (q i)≠halfPlaneColor (q j) := by
    intro same
    have G := halfplane_same_color_positive (q i) (q j) (hq i) (hq j) (hqp i) (hqp j) same
    dsimp only [q] at G
    rw [directed_plane_score] at G
    have H := hneg i.succ j.succ (fun eq=>ne (Fin.succ_inj.mp eq))
    have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left H (AwgnFieldToolkit.le_of_lt (hpos 0))
    change 0<score (z 0) (z 0)*score (z i.succ) (z j.succ) at G
    grind
  obtain ⟨i,hi⟩ := three_distinct_colors_have_middle _ distinct
  have col : perp a (z i.succ)=0 := (halfplane_color_middle_iff _).mp hi
  have E : i=0 ∨ i=1 ∨ i=2 := by omega
  have nxt : ∃ j k : Fin 3,i≠j ∧ i≠k ∧ j≠k := by
    rcases E with E|E|E <;> subst i
    · exact ⟨1,2,by decide,by decide,by decide⟩
    · exact ⟨0,2,by decide,by decide,by decide⟩
    · exact ⟨0,1,by decide,by decide,by decide⟩
  obtain ⟨j,k,ij,ik,jk⟩ := nxt
  have O := collinear_nonacute_nonzero_are_opposite a (z i.succ) (hpos 0) (hpos _) (hq i) col
  have polar l (il : i≠l) : score a (z l.succ)=0 :=
    planar_opposite_finite_polar a (z i.succ) (z l.succ) O (hq l)
      (hneg _ _ (fun e=>il (Fin.succ_inj.mp e)))
  have oj := polar j ij
  have ok := polar k ik
  have O₂ := collinear_nonacute_nonzero_are_opposite (z j.succ) (z k.succ)
    (hpos _) (hpos _) (hneg _ _ (fun e=>jk (Fin.succ_inj.mp e)))
    (orthogonal_planar_pair_collinear _ _ _ (hpos 0) oj ok)
  exact ⟨i,j,k,ij,ik,jk,O,O₂,oj,ok⟩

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
