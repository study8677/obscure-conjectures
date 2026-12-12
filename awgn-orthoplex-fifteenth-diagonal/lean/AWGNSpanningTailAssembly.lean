import AWGNNormalizedBalance
import AWGNRescaledProjectionLimits
import AWGNSpanningBarycentricLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_nonneg coordinates dot dot_coordinates)

theorem convergence_after_common_tail (x : Nat→R) (a : R) (h : RealConverges x a) (J : Nat) :
    RealConverges (fun t=>x (t+J)) a := by
  intro ε hε
  obtain ⟨N,H⟩ := h ε hε
  exact ⟨N,fun t ht=>H _ (by omega)⟩

theorem divergence_after_common_tail (T : Nat→R) (h : DivergesPositively T) (J : Nat) :
    DivergesPositively (fun t=>T (t+J)) := by
  intro M
  obtain ⟨N,H⟩ := h M
  exact ⟨N,fun t ht=>H _ (by omega)⟩

theorem positive_sequence_family_boxes {m : Nat} (x : Nat→Fin m→R) (u : Fin m→R)
    (h : ∀ i,RealConverges (fun t=>x t i) (u i)) (h0 : ∀ i,0<u i) :
    ∃ L U:R,0<L ∧ 0<U ∧ ∃ N,∀ t,N≤t→∀ i,L≤x t i ∧ x t i≤U := by
  obtain ⟨L,hL,N,H⟩ := uniform_fin_positive_floors (fun c t i=>c≤x t i)
    (fun a b t i ab bt=>AwgnFieldToolkit.le_trans ab bt)
    (fun i=>by
      have P := h0 i
      obtain ⟨J,F⟩ := h i (u i/2) (by grind)
      exact ⟨u i/2,by grind,J,fun t ht=>by have G:=F t ht;grind⟩)
  obtain ⟨U,hU,M,J⟩ := uniform_finite_boxes (fun c t i=>x t i≤c)
    (fun a b t i ab bt=>AwgnFieldToolkit.le_trans bt ab)
    (fun i=>by
      obtain ⟨B,hB,N,F⟩ := eventual_bound _ _ (h i)
      exact ⟨B,hB,N,fun t ht=>(F t ht).2⟩)
  exact ⟨L,U,hL,hU,N+M,fun t ht i=>⟨H t (by omega) i,J t (by omega) i⟩⟩

theorem normal_tail_pair_cancellation {m : Nat} (A : Fin m→Fin (m+2)→R)
    (h : TrivialKernel (normalHead A)) (Y : Fin 3→Fin (m+2)→R)
    (v : Fin 3→R) (hY : ∀ i j,dot (A i) (Y j)=0)
    (h₀ : finSum (fun j=>v j*normalTail (Y j) 0)=0)
    (h₁ : finSum (fun j=>v j*normalTail (Y j) 1)=0) :
    coordinates Y v=fun _=>0 := by
  have H i : dot (A i) (coordinates Y v)=0 := by
    rw [dot_coordinates]
    simp only [hY,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
  apply normal_graph_same_tail A h _ _ H (fun i=>AwgnFieldProjection.dot_zero_right _)
  funext j
  have J : j=0 ∨ j=1 := by omega
  rcases J with J|J
  · subst j; exact h₀
  · subst j; exact h₁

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
