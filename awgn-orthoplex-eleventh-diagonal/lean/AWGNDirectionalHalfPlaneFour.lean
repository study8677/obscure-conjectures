import AWGNHalfPlaneFourSelector

namespace AwgnCompletion.PlanarAux
local notation "R" => RatCompletion

def directedPlane (a x : Point) : Point := ⟨score a x,perp a x⟩

theorem directed_plane_score (a x y : Point) :
    score (directedPlane a x) (directedPlane a y)=score a a*score x y := by
  have H := perpendicular_identity a x y
  simp only [directedPlane,score] at H ⊢
  grind

theorem directional_halfplane_four_selector (a : Point) (z : Fin 4→Point)
    (ha : 0<score a a) (h : ∀ i,score a (z i)≤0) :
    ∃ L : List (Fin 4×Fin 4), L.length=3 ∧ NoMixedOrientation L ∧
      (∀ e∈L,e.1≠e.2) ∧
      0≤(L.map (fun e=>score (z e.1) (z e.2))).foldr (·+·) 0 := by
  obtain ⟨L,len,hL,ne,hp⟩ := halfplane_four_selector (fun i=>directedPlane a (z i)) h
  refine ⟨L,len,hL,ne,?_⟩
  have E (M : List (Fin 4×Fin 4)) :
      (M.map (fun e=>score (directedPlane a (z e.1)) (directedPlane a (z e.2)))).foldr (·+·) 0 =
        score a a*(M.map (fun e=>score (z e.1) (z e.2))).foldr (·+·) 0 := by
    induction M with
    | nil => simp [AwgnFieldToolkit.mul_zero]
    | cons j M ih =>
      simp only [List.map_cons,List.foldr_cons]
      rw [ih,directed_plane_score]
      grind
  change 0≤(L.map (fun e=>score (directedPlane a (z e.1)) (directedPlane a (z e.2)))).foldr (·+·) 0 at hp
  rw [E] at hp
  by_cases H : 0≤(L.map (fun e=>score (z e.1) (z e.2))).foldr (·+·) 0
  · exact H
  · have G := AwgnFieldToolkit.mul_pos ha
      (show 0< -((L.map (fun e=>score (z e.1) (z e.2))).foldr (·+·) 0) by grind)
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
