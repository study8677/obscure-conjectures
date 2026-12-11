import AWGNMovingComplement

namespace AwgnCompletion
open AwgnFieldProjection (coordinates CoordinateIndependent joinVectors join_coordinates finSum)
local notation "R" => RatCompletion

noncomputable def liftedRelation {m k d : Nat} (B : Nat→Fin m→Fin d→R)
    (F : Nat→Fin k→Fin d→R) (c : Fin (m+k)→R) (t : Nat) : Fin (m+k)→R :=
  Fin.addCases
    (movingCoefficients B (fun t j=> -coordinates (F t) (fun i=>c (Fin.natAdd m i)) j) t)
    (fun i=>c (Fin.natAdd m i))

theorem lifted_relation_limit {m k d : Nat} (B : Nat→Fin m→Fin d→R)
    (F : Nat→Fin k→Fin d→R) (B0 : Fin m→Fin d→R) (F0 : Fin k→Fin d→R)
    (c : Fin (m+k)→R) (h0 : CoordinateIndependent B0)
    (hB : ∀ i j,RealConverges (fun t=>B t i j) (B0 i j))
    (hF : ∀ i j,RealConverges (fun t=>F t i j) (F0 i j))
    (hc : ∀ j,coordinates (joinVectors B0 F0) c j=0) :
    ∀ i,RealConverges (fun t=>liftedRelation B F c t i) (c i) := by
  let u := fun t j=> -coordinates (F t) (fun i=>c (Fin.natAdd m i)) j
  let u0 := fun j=> -coordinates F0 (fun i=>c (Fin.natAdd m i)) j
  have hu j : RealConverges (fun t=>u t j) (u0 j) :=
    limit_neg _ _ (limit_finSum _ _ (fun i=>limit_mul _ _ _ _
      (limit_const (c (Fin.natAdd m i))) (hF i j)))
  have hEq : coordinates B0 (fun i=>c (Fin.castAdd k i))=u0 := by
    funext j
    have H := hc j
    rw [join_coordinates] at H
    dsimp [u0]
    grind
  have H := moving_coefficients_limit B B0 u u0 h0 hB hu
  rw [coefficients_eq_of_representation B0 h0 u0 _ hEq] at H
  intro i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simpa only [liftedRelation,Fin.addCases_left] using H j
  · simpa only [liftedRelation,Fin.addCases_right] using limit_const (c (Fin.natAdd m j))

theorem lifted_relation_eventually_exact {m k d : Nat} (B : Nat→Fin m→Fin d→R)
    (F : Nat→Fin k→Fin d→R) (B0 : Fin m→Fin d→R)
    (c : Fin (m+k)→R) (h0 : CoordinateIndependent B0)
    (hB : ∀ i j,RealConverges (fun t=>B t i j) (B0 i j))
    (hspan : ∃ N,∀ t,N≤t→∃ a,coordinates (B t) a=
      fun j=> -coordinates (F t) (fun i=>c (Fin.natAdd m i)) j) :
    ∃ N,∀ t,N≤t → ∀ j,coordinates (joinVectors (B t) (F t)) (liftedRelation B F c t) j=0 := by
  let u := fun t j=> -coordinates (F t) (fun i=>c (Fin.natAdd m i)) j
  obtain ⟨A,hA⟩ := eventual_representation_of_moving_span B B0 h0 hB
  obtain ⟨N,hN⟩ := hspan
  refine ⟨A+N,fun t ht j=>?_⟩
  have hs : ∃ a,coordinates (B t) a=u t := hN t (by omega)
  have H := congrFun (hA t (by omega) u hs) j
  rw [join_coordinates]
  simp only [liftedRelation,Fin.addCases_left,Fin.addCases_right]
  change coordinates (B t) (movingCoefficients B u t) j +
    coordinates (F t) (fun i=>c (Fin.natAdd m i)) j=0
  rw [H]
  dsimp [u]
  grind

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
