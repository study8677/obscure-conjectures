import AWGNSpanningBarycentricAlgebra

namespace AwgnCompletion.PlanarAux
local notation "R" => RatCompletion

theorem limit_planar_perp (a b : Nat→Point) (A B : Point)
    (a₁ : RealConverges (fun t=>(a t).x) A.x) (a₂ : RealConverges (fun t=>(a t).y) A.y)
    (b₁ : RealConverges (fun t=>(b t).x) B.x) (b₂ : RealConverges (fun t=>(b t).y) B.y) :
    RealConverges (fun t=>perp (a t) (b t)) (perp A B) :=
  limit_sub _ _ _ _ (limit_mul _ _ _ _ a₁ b₂) (limit_mul _ _ _ _ a₂ b₁)

theorem eventual_positive_barycentric_cancellation
    (a b c : Nat→Point) (A B C : Point)
    (a₁ : RealConverges (fun t=>(a t).x) A.x) (a₂ : RealConverges (fun t=>(a t).y) A.y)
    (b₁ : RealConverges (fun t=>(b t).x) B.x) (b₂ : RealConverges (fun t=>(b t).y) B.y)
    (c₁ : RealConverges (fun t=>(c t).x) C.x) (c₂ : RealConverges (fun t=>(c t).y) C.y)
    (p q r : R) (hp : 0<p) (hq : 0<q) (hr : 0<r)
    (hdet : perp A B≠0)
    (hx : p*A.x+q*B.x+r*C.x=0) (hy : p*A.y+q*B.y+r*C.y=0) :
    ∃ N,∀ t,N≤t→
      0<detWeightA (a t) (b t) (c t) ∧ 0<detWeightB (a t) (b t) (c t) ∧
      0<detWeightC (a t) (b t) ∧
      detWeightA (a t) (b t) (c t)*(a t).x + detWeightB (a t) (b t) (c t)*(b t).x +
        detWeightC (a t) (b t)*(c t).x=0 ∧
      detWeightA (a t) (b t) (c t)*(a t).y + detWeightB (a t) (b t) (c t)*(b t).y +
        detWeightC (a t) (b t)*(c t).y=0 := by
  obtain ⟨H₁,H₂,H₃⟩ := det_weights_strict_if_positive_span A B C p q r hp hq hr hdet hx hy
  have P := limit_planar_perp a b A B a₁ a₂ b₁ b₂
  have Q := limit_planar_perp b c B C b₁ b₂ c₁ c₂
  have U := limit_planar_perp c a C A c₁ c₂ a₁ a₂
  obtain ⟨N,hN⟩ := limit_strict_positive_eventually (limit_mul _ _ _ _ P Q) H₁
  obtain ⟨M,hM⟩ := limit_strict_positive_eventually (limit_mul _ _ _ _ P U) H₂
  obtain ⟨J,hJ⟩ := limit_strict_positive_eventually (limit_mul _ _ _ _ P P) H₃
  refine ⟨N+M+J,fun t ht=>⟨hN t (by omega),hM t (by omega),hJ t (by omega),?_⟩⟩
  exact det_weights_cancel (a t) (b t) (c t)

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
