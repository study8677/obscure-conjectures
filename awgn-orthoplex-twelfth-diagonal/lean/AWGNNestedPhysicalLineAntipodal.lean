import AWGNEighthCoupledPhysicalLineFrame
import AWGNResidualAntipodalDirection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)

theorem fixed_compressed_line_antipodal {h : Nat}
    (E : Fin h→Fin (h+1)→R) (EI : CoordinateIndependent E)
    (p q : Fin (h+1)→R) (pN : ∀ i,dot (E i) p=0) (qN : ∀ i,dot (E i) q=0)
    (pp : 0<dot p p) (qp : 0<dot q q) (pq : dot p q≤0) :
    ∃ c:R,0<c ∧ ∀ j,p j= -(c*q j) := by
  obtain ⟨C,pres,_⟩ := fixed_normal_subspace_dot_compression E EI
  have one (v w : Fin 1→R) : dot v w=v 0*w 0 := by
    unfold dot
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have pair := pres p q pN
  have pp' := pres p p pN
  have qp' := pres q q qN
  rw [one] at pair pp' qp'
  have K : dot q q*dot p p-dot q p*dot q p≤0 := by
    rw [dot_comm q p,←pair,←pp',←qp']
    grind only
  exact degenerate_nonacute_nonzero_is_antipodal q p qp pp pq K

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
