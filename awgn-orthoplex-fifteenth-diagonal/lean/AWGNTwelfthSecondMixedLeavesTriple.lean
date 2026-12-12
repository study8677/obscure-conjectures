import AWGNTwelfthCalibratedMixedPairLastGuardComplete
import AWGNTwelfthRankThreeDisjointGuardEnergy
import AWGNTwelfthMixedGuardLocalizesHistory
import AWGNTwelfthTwiceActivatedHeadClosed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

set_option maxHeartbeats 2500000 in
theorem FirstMixedGuardFamilyPacket.second_mixed_only_historical_triple_route {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : LowOneGuardInitialActivationSixResidual B i j d P y} {I : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacket H I)
    (ii : Function.Injective I) (ni : ∀ u,I u≠i)
    (rank : B.k i+(B.k (I 0)+B.k (I 1))=3)
    (e : Fin B.b) (ed : e≠d) (de : dot (v (B.D d)) (v (B.D e))=0)
    (ep : 0<dot (v (B.D e)) (v (B.D e)))
    (iz : (P.cov i).pk.weight=0) (r₀ : R) (rp₀ : 0<r₀)
    (op₀ : ∀ a,(P.cov i).pk.val a+r₀*v (B.D d) a=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a))
    (remain : R0.remainingGuardCircuit e) :
    Nonempty (ThreeGroupSubtargetWitness (fun D=>D∈base) Z B.F) ∨
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) ∨
    B.opposed_two_macros P ∨ B.hasOneOriginalGuardTriple P ∨
    ∃ u : Fin 2,R0.Ω=0 ∧ (P.cov (I u)).pk.weight=0 ∧ PositiveTripleCancellation R0.x (P.cov (I u)).pk.val (v (B.D e)) ∧
      (∀ k,k≠u→(P.cov (I k)).pk.val=(fun _=>0)) ∧ ∀ a,y a=(fun _=>0) := by
  rcases R0.guard_circuit_localizes_history ii e remain with old|triple|disjoint|⟨z,opp⟩|mix|hist
  · exact Or.inr (Or.inr (Or.inl old))
  · exact Or.inr (Or.inr (Or.inr (Or.inl triple)))
  · obtain ⟨u,uz,op⟩ := disjoint
    obtain ⟨q,qp,oq⟩ := positive_pair_ratio op
    let w := omitFamilyIndex u (0:Fin 1)
    have wu : w≠u := omitFamilyIndex_not u 0
    have ku : I u≠I w := fun e=>wu (ii e.symm)
    have rkk : (B.k i+B.k (I u))+B.k (I w)=3 := by
      have c : ∀ a : Fin 2,a=0 ∨ a=1 := by decide
      obtain a|a := c u <;> obtain b|b := c w
      · exact (wu (b.trans a.symm)).elim
      · rw [a,b];omega
      · rw [a,b];omega
      · exact (wu (b.trans a.symm)).elim
    rcases B.mixed_disjoint_guards_complete P i (I u) (I w) (Ne.symm (ni u)) (Ne.symm (ni w)) ku
      rkk d e (Ne.symm ed) y yl iz uz r₀ q rp₀ qp op₀ oq K0 sp with done|stable
    · exact Or.inl done
    · exact Or.inr (Or.inl stable)
  · rcases R0.twice_activated_head_closes ii ni rank e ed de ep iz r₀ rp₀ op₀ K0 sp yl z opp with done|stable|old
    · exact Or.inl done
    · exact Or.inr (Or.inl stable)
    · exact Or.inr (Or.inr (Or.inl old))
  · obtain ⟨u,wz,jz,op⟩ := mix
    obtain ⟨r,rp,re⟩ := positive_pair_ratio op
    let w := omitFamilyIndex u (0:Fin 1)
    have wu : w≠u := omitFamilyIndex_not u 0
    have ku : I u≠I w := fun e=>wu (ii e.symm)
    have rkk : (B.k i+B.k (I u))+B.k (I w)=3 := by
      have c : ∀ a : Fin 2,a=0 ∨ a=1 := by decide
      obtain a|a := c u <;> obtain b|b := c w
      · exact (wu (b.trans a.symm)).elim
      · rw [a,b];omega
      · rw [a,b];omega
      · exact (wu (b.trans a.symm)).elim
    have ip := B.kpos i
    have up := B.kpos (I u)
    have wp := B.kpos (I w)
    have rk : B.k i+1+B.k (I w)=3 := by omega
    have pair : B.k (I u)=1 := by omega
    exact Or.inr (Or.inl (R0.calibrated_retained_pair_then_guard_closes (I u) (I w) (Ne.symm (ni w)) ku
      rk e ed de (Ne.symm (ni u)) pair iz r₀ rp₀ op₀ ep K0 wz jz r rp re sp yl))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hist)))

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
