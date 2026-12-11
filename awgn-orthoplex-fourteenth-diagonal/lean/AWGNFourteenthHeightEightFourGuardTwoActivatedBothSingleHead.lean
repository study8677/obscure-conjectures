import AWGNFourteenthHeightEightHeadAbsorbsAllSpares
import AWGNFourteenthHeightEightRetainedAbsorbsAll

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 14500000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_four_guard_two_activated_both_single_head {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 2→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 2→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j=2) (ij : i≠j) (iz : (P.cov i).pk.weight=0)
    (r : Fin 2→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (σ : Nat→Nat) (ss : StrictSteps σ) (O : HistoricalCompactOn H.stage P.W0 ω v σ)
    (a b : R) (only : (0<a ∧ b=0) ∨ (a=0 ∧ 0<b))
    (c : Fin 2→R) (cp : ∀ k,0<c k)
    (rel : ∀ p,a*O.val p+b*(P.cov j).pk.val p+coordinates (fun k=>v (B.D (l k))) c p=0)
    (hw : 0<a→O.weight=0) (pw : 0<b→(P.cov j).pk.weight=0)
    (oj : b=0→∀ k,dot (v (B.D (l k))) (P.cov j).pk.val=0)
    (oy : ∀ k u,dot (v (B.D (l k))) (y u)=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  let W := fun k=>v (B.D (l k))
  have scale (x : Fin (n+7)→R) (u : R) (up : 0<u)
      (sum : ∀ p,u*x p+coordinates W c p=0) :
      x=(fun p=> -(coordinates W (fun k=>c k/u) p)) := by
    funext p
    change x p= -(coordinates W (fun k=>c k/u) p)
    have eq : (fun k=>c k/u)=(fun k=>(1/u)*c k) := funext (fun k=>by grind only)
    rw [eq,AwgnFieldProjection.coordinates_scale]
    have h := congrArg (fun z:R=>z*(1/u)) (sum p)
    have g := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show u≠0 by grind only)
    grind only
  have guardA k : dot (v (B.D (l k))) (P.cov i).pk.val=0 := by
    let X := fun j=>v (B.D (d j))
    have e : (P.cov i).pk.val=(fun p=>(-1:R)*coordinates X r p) := by
      rw [relA];funext p;dsimp [X];grind only
    rw [e,dot_scale_right_real,AwgnFieldProjection.dot_coordinates]
    have z : (fun j=>r j*dot (v (B.D (l k))) (X j))=(fun _=>0) := by
      funext j
      rw [AwgnFieldProjection.dot_comm (v (B.D (l k))),show dot (X j) (v (B.D (l k)))=0 from cross j k,AwgnFieldToolkit.mul_zero]
    rw [z,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.mul_zero]
  rcases only with ⟨a',bz⟩|⟨az,b'⟩
  · have rr p : a*O.val p+coordinates W c p=0 := by
      simpa only [bz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] using rel p
    exact H.height_eight_head_absorbs_all_spares_then_final_line l li dl cross (by omega) σ ss O (hw a') _
      (fun k=>(dual_positive_quantities_nonzero _ _ (cp k) a').2.2.2) (scale _ _ a' rr) oy (oj bz) K0 sp yl
  · have rr p : b*(P.cov j).pk.val p+coordinates W c p=0 := by
      simpa only [az,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] using rel p
    exact H.height_eight_retained_absorbs_all_disjoint l li ij dl cross (by omega) iz (pw b') r rp relA _
      (fun k=>(dual_positive_quantities_nonzero _ _ (cp k) b').2.2.2) (scale _ _ b' rr) guardA oy K0 sp yl

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
