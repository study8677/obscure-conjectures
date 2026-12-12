import AWGNTwelfthMixedGuardLocalizesHistory
import AWGNTwelfthTwiceActivatedHeadClosed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

set_option maxHeartbeats 2500000 in
theorem FirstMixedGuardFamilyPacket.second_mixed_guard_dispatch {m n f h : Nat} {base : List (CentroidBlock m)}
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
    (∃ u : Fin 2,(P.cov (I u)).pk.weight=0 ∧ PositivePairCancellation (P.cov (I u)).pk.val (v (B.D e))) ∨
    (∃ u : Fin 2,R0.Ω=0 ∧ (P.cov (I u)).pk.weight=0 ∧ PositivePairCancellation R0.x (P.cov (I u)).pk.val) ∨
    ∃ u : Fin 2,R0.Ω=0 ∧ (P.cov (I u)).pk.weight=0 ∧ PositiveTripleCancellation R0.x (P.cov (I u)).pk.val (v (B.D e)) ∧
      (∀ k,k≠u→(P.cov (I k)).pk.val=(fun _=>0)) ∧ ∀ a,y a=(fun _=>0) := by
  rcases R0.guard_circuit_localizes_history ii e remain with old|triple|disjoint|⟨z,opp⟩|mix|hist
  · exact Or.inr (Or.inr (Or.inl old))
  · exact Or.inr (Or.inr (Or.inr (Or.inl triple)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl disjoint))))
  · rcases R0.twice_activated_head_closes ii ni rank e ed de ep iz r₀ rp₀ op₀ K0 sp yl z opp with done|stable|old
    · exact Or.inl done
    · exact Or.inr (Or.inl stable)
    · exact Or.inr (Or.inr (Or.inl old))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl mix)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hist)))))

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
