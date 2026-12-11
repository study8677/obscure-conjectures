import AWGNTwelfthSecondMixedGuardDispatch
import AWGNTenthAlignedDisjointGuardActivationSixResidual
import AWGNTwoHistoryCompactAlignment

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 7600000 in
theorem TenthLowFamilyLabelsSixResidual.mixed_disjoint_guard_histories_aligned {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j : Fin B.q) (ij : i≠j) (d e : Fin B.b) (de : d≠e)
    (y : Fin f→Fin (n+6)→R) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a))
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r q : R) (rp : 0<r) (qp : 0<q)
    (op : ∀ a,(P.cov i).pk.val a+r*v (B.D d) a=0)
    (oq : ∀ a,(P.cov j).pk.val a+q*v (B.D e) a=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) :
    ∃ (A : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.activatesOneSites i d) (B.activatesOneProbes i d))
      (C : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.activatesOneSites j e) (B.activatesOneProbes j e)),
      ∃ time : (∀ t,C.σ t=A.σ t),
      (∀ a b,B.activatesOneSites i d a≠B.activatesOneSites j e b) ∧
      (∀ a b,dot (B.activatesOneProbes i d a) (B.activatesOneProbes j e b)=0) ∧
      ∃ σ : Nat→Nat,StrictSteps σ ∧
        Nonempty (HistoricalCompactOn A P.W0 ω v σ) ∧
        Nonempty (HistoricalCompactOn (C.withExactScheduleSix A.σ time) P.W0 ω v σ) := by
  obtain ⟨H⟩ := B.low_one_guard_initial_activation i j ij d P iz r rp op K0 sp y yl
  obtain ⟨J,A,C,time,eq,sep,orth⟩ := H.align_second_disjoint_guard e ij de q qp jz oq K0 sp yl
  have time' t : C.σ t=A.σ t := congrFun time.symm t
  let C' := C.withExactScheduleSix A.σ time'
  obtain ⟨σ,ss,PA,PC⟩ := two_histories_compact_on_common_tail A C' P.WL H.mem H.inj J.mem J.inj sp ω v P.iw P.iv
  exact ⟨A,C,time',sep,orth,σ,ss,PA,PC⟩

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
