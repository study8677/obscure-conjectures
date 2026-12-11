import AWGNAffineCentroid
import OrderedFieldBlockJoin

namespace AwgnCompletion
open AwgnFieldProjection (coordinates codeGram codeGram_matVec codeGram_kernel_iff
  CoordinateIndependent basis_spans joinVectors independent_orthogonal_join join_coordinates
  dot dot_comm dot_coordinates dot_add_right finSum finSum_zero)
local notation "R" => RatCompletion

theorem complement_basis_spans {m k : Nat}
    (V : Fin m→Fin (m+k)→R) (W : Fin k→Fin (m+k)→R)
    (hV : CoordinateIndependent V) (hW : CoordinateIndependent W)
    (hVW : ∀ i j,dot (V i) (W j)=0)
    (x : Fin (m+k)→R) (hx : ∀ j,dot (W j) x=0) :
    ∃ a,coordinates V a=x := by
  obtain ⟨c,hc⟩ := basis_spans (joinVectors V W) (independent_orthogonal_join V W hV hW hVW) x
  let a : Fin m→R := fun i=>c (Fin.castAdd k i)
  let b : Fin k→R := fun i=>c (Fin.natAdd m i)
  have hxE : x=fun j=>coordinates V a j+coordinates W b j := by
    funext j
    rw [←hc,join_coordinates]
  have hkb : ∀ i,AwgnFieldProjection.matVec (codeGram W) b i=0 := by
    intro i
    rw [codeGram_matVec]
    have huv : dot (W i) (coordinates V a)=0 := by
      rw [dot_coordinates]
      have Ho : ∀ j,dot (W i) (V j)=0 := fun j=>(dot_comm _ _).trans (hVW j i)
      simp only [Ho,AwgnFieldToolkit.mul_zero,finSum_zero]
    have H := hx i
    rw [hxE,dot_add_right,huv] at H
    grind
  have hb := hW b ((codeGram_kernel_iff W b).mp hkb)
  have hz : coordinates W b=fun _=>0 := by
    funext j
    simp only [coordinates,hb,AwgnFieldToolkit.zero_mul,finSum_zero]
  refine ⟨a,?_⟩
  rw [hxE,hz]
  funext j
  grind

theorem moving_independent_eventually {m d : Nat} (V : Nat→Fin m→Fin d→R)
    (V0 : Fin m→Fin d→R) (h0 : CoordinateIndependent V0)
    (hV : ∀ i j,RealConverges (fun t=>V t i j) (V0 i j)) :
    ∃ N,∀ t,N≤t→CoordinateIndependent (V t) := by
  let A := fun t=>codeGram (V t)
  let A0 := codeGram V0
  have hk := independent_gram_trivial V0 h0
  have hA : ∀ i j,RealConverges (fun t=>A t i j) (A0 i j) :=
    fun i j=>limit_dot _ _ _ _ (hV i) (hV j)
  obtain ⟨N,H⟩ := limit_invertibility_stable A A0 (matrixInverse A0 hk) hA
    (matrix_inverse_left A0 hk)
  exact ⟨N,fun t ht c hc=>H t ht c ((codeGram_kernel_iff (V t) c).mpr hc)⟩

theorem moving_complement_basis_spans {m k : Nat}
    (V : Nat→Fin m→Fin (m+k)→R) (W : Nat→Fin k→Fin (m+k)→R)
    (V0 : Fin m→Fin (m+k)→R) (W0 : Fin k→Fin (m+k)→R)
    (hV0 : CoordinateIndependent V0) (hW0 : CoordinateIndependent W0)
    (hV : ∀ i j,RealConverges (fun t=>V t i j) (V0 i j))
    (hW : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (hVW : ∃ N,∀ t,N≤t→∀ i j,dot (V t i) (W t j)=0) :
    ∃ N,∀ t,N≤t→∀ x,(∀ j,dot (W t j) x=0)→
      ∃ a,coordinates (V t) a=x := by
  obtain ⟨N,hN⟩ := moving_independent_eventually V V0 hV0 hV
  obtain ⟨J,hJ⟩ := moving_independent_eventually W W0 hW0 hW
  obtain ⟨K,hK⟩ := hVW
  exact ⟨N+J+K,fun t ht=>complement_basis_spans (V t) (W t)
    (hN t (by omega)) (hJ t (by omega)) (hK t (by omega))⟩

theorem moving_residual_eventually_orthogonal {m d : Nat} (W : Nat→Fin m→Fin d→R)
    (W0 : Fin m→Fin d→R) (h0 : CoordinateIndependent W0)
    (hW : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) :
    ∃ N,∀ t,N≤t→∀ x : Nat→Fin d→R,∀ i,dot (W t i) (movingResidual W x t)=0 := by
  let A := fun t=>codeGram (W t)
  let A0 := codeGram W0
  have hk := independent_gram_trivial W0 h0
  have hA : ∀ i j,RealConverges (fun t=>A t i j) (A0 i j) :=
    fun i j=>limit_dot _ _ _ _ (hW i) (hW j)
  obtain ⟨N,hN⟩ := limit_invertibility_stable A A0 (matrixInverse A0 hk) hA
    (matrix_inverse_left A0 hk)
  refine ⟨N,fun t ht x i=>?_⟩
  have H : TrivialKernel (A t) := hN t ht
  unfold movingResidual
  change dot (W t i) (fun j=>x t j-coordinates (W t)
    (AwgnFieldProjection.matVec (eventualInverse A t) (fun k=>dot (W t k) (x t))) j)=0
  rw [AwgnFieldProjection.dot_sub,←codeGram_matVec,eventual_inverse_eq A t H]
  change dot (W t i) (x t)-
    AwgnFieldProjection.matVec (A t)
      (AwgnFieldProjection.matVec (matrixInverse (A t) H) (fun k=>dot (W t k) (x t))) i=0
  rw [matrix_inverse_right]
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
