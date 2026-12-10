import AWGNProjectionVanishing

namespace AwgnCompletion
open AwgnFieldProjection (codeGram codeGram_matVec coordinates CoordinateIndependent dot matVec)
local notation "R" => RatCompletion

noncomputable def movingCoefficients {m d : Nat} (V : Nat→Fin m→Fin d→R)
    (x : Nat→Fin d→R) (t : Nat) : Fin m→R :=
  matVec (eventualInverse (fun t=>codeGram (V t)) t)
    (fun i=>dot (V t i) (x t))

theorem moving_coefficients_limit {m d : Nat} (V : Nat→Fin m→Fin d→R)
    (V0 : Fin m→Fin d→R) (x : Nat→Fin d→R) (x0 : Fin d→R)
    (h0 : CoordinateIndependent V0)
    (hV : ∀ i j,RealConverges (fun t=>V t i j) (V0 i j))
    (hx : ∀ j,RealConverges (fun t=>x t j) (x0 j)) :
    ∀ i, RealConverges (fun t=>movingCoefficients V x t i) (projectionCoefficients V0 h0 x0 i) := by
  let A := fun t=>codeGram (V t)
  let A0 := codeGram V0
  let p := fun t i=>dot (V t i) (x t)
  let p0 := fun i=>dot (V0 i) x0
  have hA : ∀ i j,RealConverges (fun t=>A t i j) (A0 i j) :=
    fun i j=>limit_dot _ _ _ _ (hV i) (hV j)
  have hp : ∀ i,RealConverges (fun t=>p t i) (p0 i) :=
    fun i=>limit_dot _ _ _ _ (hV i) hx
  have h := independent_gram_trivial V0 h0
  have Er : matVec (matrixInverse A0 h) p0=projectionCoefficients V0 h0 x0 := by
    apply matVec_injective A0 h
    rw [matrix_inverse_right]
    exact (linearSolve_spec _ _ _).symm
  intro i
  have Q := limit_matVec (eventualInverse A) p (matrixInverse A0 h) p0
    (limit_eventual_inverse A A0 h hA) hp i
  rwa [Er] at Q

theorem coefficients_eq_of_representation {m d : Nat} (V : Fin m→Fin d→R)
    (h : CoordinateIndependent V) (x : Fin d→R) (c : Fin m→R)
    (hc : coordinates V c=x) : projectionCoefficients V h x=c := by
  apply matVec_injective (codeGram V) (independent_gram_trivial V h)
  unfold projectionCoefficients
  rw [linearSolve_spec]
  funext i
  rw [codeGram_matVec,hc]

theorem eventual_representation_of_moving_span {m d : Nat} (V : Nat→Fin m→Fin d→R)
    (V0 : Fin m→Fin d→R) (h0 : CoordinateIndependent V0)
    (hV : ∀ i j,RealConverges (fun t=>V t i j) (V0 i j)) :
    ∃ N,∀ t,N≤t → ∀ x : Nat→Fin d→R, (∃ c,coordinates (V t) c=x t) →
      coordinates (V t) (movingCoefficients V x t)=x t := by
  let A := fun t=>codeGram (V t)
  let A0 := codeGram V0
  have hA : ∀ i j,RealConverges (fun t=>A t i j) (A0 i j) :=
    fun i j=>limit_dot _ _ _ _ (hV i) (hV j)
  have hk := independent_gram_trivial V0 h0
  obtain ⟨N,hN⟩ := limit_invertibility_stable A A0 (matrixInverse A0 hk) hA
    (matrix_inverse_left A0 hk)
  refine ⟨N,fun t ht x ⟨c,hc⟩=>?_⟩
  have E : movingCoefficients V x t=c := by
    unfold movingCoefficients
    have hj : TrivialKernel (A t) := hN t ht
    change matVec (eventualInverse A t) (fun i=>dot (V t i) (x t))=c
    rw [eventual_inverse_eq A t hj]
    apply matVec_injective (A t) hj
    rw [matrix_inverse_right]
    funext i
    change dot (V t i) (x t)=matVec (codeGram (V t)) c i
    rw [codeGram_matVec,hc]
  rw [E,hc]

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
