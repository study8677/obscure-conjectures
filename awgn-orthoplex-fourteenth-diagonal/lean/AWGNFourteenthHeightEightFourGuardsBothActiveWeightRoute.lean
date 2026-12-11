import AWGNFourteenthHeightEightTwoPairGuardFamilyTerminal
import AWGNPositiveCircuitWeightView

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.height_eight_four_guards_both_active_weight_route {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=2) (hb : B.b=4) (hh : h=8)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (i j : Fin B.q) (ij : i≠j) (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (a b : R) (ap : 0<a) (bp : 0<b)
    (c : Fin B.b→R) (c0 : ∀ k,0≤c k) (cp : ∃ k,0<c k)
    (rel : ∀ p,a*(P.cov i).pk.val p+b*(P.cov j).pk.val p+coordinates (fun k=>v (B.D k)) c p=0)
    (ind : ∀ {e : Nat} (d : Fin e→Fin B.b),Function.Injective d→(∀ k,0<c (d k))→
      CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun k=>v (B.D (d k)))))
    (jy : ∀ k,dot (P.cov j).pk.val (y k)=0)
    (dy : ∀ k,0<c k→∀ f,dot (v (B.D k)) (y f)=0)
    (jd : ∀ k,c k=0→dot (P.cov j).pk.val (v (B.D k))=0)
    (dd : ∀ k j,0<c k→c j=0→dot (v (B.D k)) (v (B.D j))=0) :
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  obtain ⟨g,e,ge,gp,d,l,di,li,dp,lz,dis,cg⟩ := finite_guard_support_partition (fun k=>v (B.D k)) c c0 cp
  let u := fun k=>c (d k)/a
  let r := b/a
  have rp : 0<r := (dual_positive_quantities_nonzero _ _ bp ap).2.2.2
  have up k : 0<u k := (dual_positive_quantities_nonzero _ _ (dp k) ap).2.2.2
  have H p : (P.cov i).pk.val p+r*(P.cov j).pk.val p+coordinates (fun k=>v (B.D (d k))) u p=0 := by
    have eq : u=(fun k=>(1/a)*c (d k)) := funext (fun k=>by dsimp [u];grind only)
    rw [eq,AwgnFieldProjection.coordinates_scale]
    have q := rel p
    rw [cg] at q
    dsimp [r]
    have t := awgn_normalize_quad a b 1 0 ((P.cov i).pk.val p) ((P.cov j).pk.val p)
      (coordinates (fun k=>v (B.D (d k))) (fun i=>c (d i)) p) 0 ap (by grind only)
    grind only
  have count := B.two_tail_count hq i j ij
  have hc := B.height_count
  have k2 : B.k i+B.k j=2 := by omega
  exact B.height_eight_rank_two_two_macros_guard_family_terminal P i j ij k2 (by omega) d di l li dis iz jz r u rp up H
    (ind d di dp) K0 sp y yl jy (fun k=>dy (d k) (dp k)) (fun k=>jd (l k) (lz k))
    (fun k j=>dd (d k) (l j) (dp k) (lz j))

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
