import AWGNRankOneCompactTerminalTargets
import AWGNFixedOneNormalLine

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnFieldProjection

theorem post_merge_only_first_divergence_line_targetsSevenResidual {n k : Nat}
    (Raw Pr : Nat→Fin (k+1)→Fin (n+7)→R) (K : R)
    (s : Nat→Fin (k+1)→R) (g : Fin (k+1)→R)
    (V : Fin (k+1)→Fin (n+7)→R)
    (W : Fin n→Fin (n+7)→R) (E : Fin 6→Fin (n+7)→R)
    (WI : CoordinateIndependent W) (EI : CoordinateIndependent E)
    (WE : ∀ i j,dot (W i) (E j)=0)
    (VW : ∀ i j,dot (W j) (V i)=0) (VE : ∀ i j,dot (E j) (V i)=0)
    (kp : 0<k) (p : ∀ t i,0<s t i) (g0 : ∀ i,0≤g i)
    (one : ∀ i : Fin k,0<g i.succ) (z : g 0=0→∃ j,V 0 j≠0)
    (gL : ∀ i,RealConverges (fun t=>s t i) (g i))
    (vL : ∀ i j,RealConverges (fun t=>s t i*Pr t i j) (V i j))
    (rel : ∀ i j,i≠j→RelativeScoreTail (fun t=>dot (Raw t i) (Raw t j)) (fun t=>dot (Pr t i) (Pr t j)) K) :
    HasTargetDotEdges k Raw := by
  let test : Fin (n+7)→R := AwgnFieldProjection.basisVec 0
  have tp : 0<dot test test := by
    have V := basis_dot test (0:Fin (n+7))
    change dot test test=test 0 at V
    rw [V]
    dsimp [test,AwgnFieldProjection.basisVec]
    grind only
  obtain ⟨x,c,xp,eq⟩ := fixed_joined_references_force_common_line (n:=n) (h:=6) rfl W E WI EI WE V VW VE test tp
  apply only_first_compact_macro_may_diverge_line_targets Raw Pr K s g c x xp kp p g0 one ?_ gL ?_ rel
  · intro h cn
    obtain ⟨j,hn⟩ := z h
    exact hn (by rw [eq,cn,AwgnFieldToolkit.zero_mul])
  · intro i j
    rw [←eq]
    exact vL i j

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
