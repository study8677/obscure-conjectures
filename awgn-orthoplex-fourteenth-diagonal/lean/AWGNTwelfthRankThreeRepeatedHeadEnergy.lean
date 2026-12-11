import AWGNTwelfthTwiceActivatedHeadClosed
import AWGNTwelfthRankThreeTwoGuardOpposedEnergy
import AWGNTwelfthRankThreeOneGuardTripleTerminal
import AWGNCodimTwoThreeDivergenceRoutes
import AWGNTwelfthRankThreeTwoGuardsAfterOpposed
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum IndexedRank OriginData orthogBlocks CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def TenthLowFamilyLabelsSixResidual.hasRepeatedOriginalGuardOnHead {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+6)→R) : Prop :=
    ∃ (i j : Fin B.q) (d e : Fin B.b) (I : Fin 2→Fin B.q)
      (H : LowOneGuardInitialActivationSixResidual B i j d P y)
      (R0 : FirstMixedGuardFamilyPacket H I),
      Function.Injective I ∧ (∀ u,I u≠i) ∧
      B.k i+(B.k (I 0)+B.k (I 1))=3 ∧
      e≠d ∧ dot (v (B.D d)) (v (B.D e))=0 ∧
      0<dot (v (B.D e)) (v (B.D e)) ∧ (P.cov i).pk.weight=0 ∧
      (∃ r:R,0<r ∧ ∀ a,(P.cov i).pk.val a+r*v (B.D d) a=0) ∧
      R0.Ω=0 ∧ PositivePairCancellation R0.x (v (B.D e))

set_option maxHeartbeats 1300000 in
theorem TenthLowFamilyLabelsSixResidual.rank_three_repeated_original_guard_head_energy {m n f h : Nat}
    {V : Fin m→Fin (n+6)→R} {L} {O : OriginData V L} (C : IndexedRank V O)
    (full : O.flatten.Perm (List.finRange m)) (reg : C.regularBlocks=[])
    (ho : L.Pairwise orthogBlocks) (X : Nat→Fin m→Fin (n+6)→R)
    (hX : ∀ i j,RealConverges (fun t=>X t i j) (V i j)) (T : Nat→R)
    (ht : ∀ t,0<T t) (K : R) (hk : 0≤K)
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) (centroidBlocks C) ω v h)
    (hq : B.q=3) (hb : B.b=2)
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈centroidBlocks C)
      (centroidCodeScaled X T) (fun t=>(1:R)/T t) K B.A ω v B.l)
    (y : Fin f→Fin (n+6)→R) (yL : ∀ i j,RealConverges (fun t=>centroidCodeScaled X T t (B.F i) j) (y i j))
    (op : B.hasRepeatedOriginalGuardOnHead P y)
    (φ : R→R) (φ0 : ∀ a,0≤φ a) (φ1 : ∀ a,1+a≤φ a) :
    (∃ τ : Nat→Nat, StrictSteps τ ∧ ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((f+2:Nat):R))*(((f+2:Nat):R))-((f+2:Nat):R))-ε≤
        orderedTangentEnergy φ (T (τ t)*T (τ t)) (X (τ t))) := by
  have sp t : 0<(1:R)/T t := inverse_positive_of_positive _ (ht t)
  obtain ⟨i,j,d,e,I,H,R0,ii,ni,rk,ed,de,ep,iz,⟨r,rp,pr⟩,z,opp⟩ := op
  rcases R0.twice_activated_head_closes ii ni rk e ed de ep iz r rp pr hk sp yL z opp with
    three|stable|old
  · obtain ⟨q⟩ := three
    exact ⟨q.σ,q.ss,q.energy C full reg ho X hX T B.fm B.fi φ φ0 φ1⟩
  · obtain ⟨q⟩ := stable
    have p := q.energy C full reg ho X hX T B.fm B.fi (by omega) φ φ0 φ1
    simpa only [Nat.add_comm 2 f] using (show ∃ τ : Nat→Nat, StrictSteps τ ∧ ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*((((2+f:Nat):R))*(((2+f:Nat):R))-((2+f:Nat):R))-ε≤orderedTangentEnergy φ (T (τ t)*T (τ t)) (X (τ t)) from
      ⟨q.σ,q.ss,p⟩)
  · exact B.rank_three_two_guard_opposed_energy C full reg ho X hX T ht K hk hq hb P old y yL φ φ0 φ1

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
