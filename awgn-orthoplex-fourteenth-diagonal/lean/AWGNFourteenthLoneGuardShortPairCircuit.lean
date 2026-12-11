import AWGNFourCoefficientSupport
import AWGNFourteenthLoneGuardShortCircuitLabels

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates joinVectors CoordinateIndependent finSum)

set_option maxHeartbeats 1300000 in
theorem FourteenthLowFamilyLabelsSevenResidual.two_row_guard_macro_circuit_is_opposition {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    {z : Nat} (E : Fin z→Fin B.q) (Ez : ∀ u,(P.cov (E u)).pk.weight=0)
    (I : Fin 2→Fin (B.b+z)) (c : Fin 2→R) (cp : ∀ u,0<c u)
    (a b : Fin 2) (ne : a≠b) (g : Fin B.b) (i : Fin z)
    (ga : I a=Fin.castAdd z g) (ib : I b=Fin.natAdd B.b i) :
    let D := joinVectors (fun i=>v (B.D i)) (fun i=>(P.cov (E i)).pk.val)
    coordinates (fun i=>D (I i)) c=(fun _=>0) →
    ∃ r:R,0<r ∧ (P.cov (E i)).pk.weight=0 ∧ (∀ u,(P.cov (E i)).pk.val u+r*v (B.D g) u=0) := by
  intro D cz
  have ga' : D (I a)=v (B.D g) := by rw [ga];simp only [D,joinVectors,Fin.addCases_left]
  have ib' : D (I b)=(P.cov (E i)).pk.val := by rw [ib];simp only [D,joinVectors,Fin.addCases_right]
  let r := c a/c b
  have p : 0<r := (dual_positive_quantities_nonzero _ _ (cp a) (cp b)).2.2.2
  refine ⟨r,p,Ez i,?_⟩
  intro u
  have h := congrFun cz u
  change finSum (fun j : Fin 2=>c j*D (I j) u)=0 at h
  rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at h
  change c 0*D (I 0) u+c 1*D (I 1) u=0 at h
  have sum : c b*(P.cov (E i)).pk.val u+c a*v (B.D g) u=0 := by
    have cases : ∀ j : Fin 2,j=0 ∨ j=1 := by decide
    rcases cases a with rfl|rfl <;> rcases cases b with rfl|rfl
    · exact (ne rfl).elim
    · rw [ga',ib'] at h
      grind only
    · rw [ib',ga'] at h
      exact h
    · exact (ne rfl).elim
  have eq := awgn_normalize_quad (c b) (c a) 0 0 ((P.cov (E i)).pk.val u) (v (B.D g) u) 0 0 (cp b)
    (by simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using sum)
  simpa only [r,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using eq

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
