import AWGNTwelfthRankThreeOpposedHeadThenRetainedGuard
import AWGNTwelfthRankThreeOpposedHeadRepeatedGuardTerminal
import AWGNTwelfthRankThreeOpposedRetainedThenHeadGuard
import AWGNTwelfthRankThreeOpposedRetainedRepeatedGuardTerminal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

set_option maxHeartbeats 1450000 in
theorem RankThreeOpposedTwoGuardPacket.head_first_proper_guard_closes {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacket H (fun _=>k)) (oldG : opposedInitialBlendGaugeHistory H)
    (ki : k≠i) (kj : k≠j) (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (d e : Fin B.b) (de : d≠e) (ort : dot (v (B.D d)) (v (B.D e))=0)
    (dp : 0<dot (v (B.D d)) (v (B.D d))) (ep : 0<dot (v (B.D e)) (v (B.D e)))
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (old : (P.cov i).pk.val=(fun u=> -(r*(P.cov j).pk.val u)))
    (wz : R0.Ω=0) (c : R) (cp : 0<c) (cx : R0.x=(fun u=> -(c*v (B.D d) u)))
    (kd : dot (v (B.D d)) (P.cov k).pk.val=0) (yd : ∀ a,dot (v (B.D d)) (y a)=0) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
      Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  obtain ⟨H1⟩ := R0.head_after_one_guard_packet oldG d (qd d) K0 sp wz c cp cx
  rcases H1.line_routes ki kj rank hb qd yl sp e de ort dp ep kd yd with win|⟨br,zf⟩
  · exact Or.inl win
  · rcases br with ⟨h0,⟨c₁,p₁,eq₁⟩,zk⟩|⟨k0,⟨c₁,p₁,eq₁⟩,za⟩
    · exact Or.inr (H1.repeated_head_absorbs_last ki kj rank qd yl K0 sp e de ort dp ep h0 c₁ p₁ eq₁ zk zf)
    · exact Or.inr (H1.retained_absorbs_last ki kj rank qd K0 sp yl e de ort dp ep iz jz r rp old
        wz c cp cx k0 c₁ p₁ eq₁ za zf)

set_option maxHeartbeats 1450000 in
theorem RankThreeOpposedTwoGuardPacket.retained_first_proper_guard_closes {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacket H (fun _=>k)) (oldG : opposedInitialBlendGaugeHistory H)
    (ki : k≠i) (kj : k≠j) (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) (K0 : 0≤K) (sp : ∀ t,0<s t)
    (d e : Fin B.b) (de : d≠e) (ort : dot (v (B.D d)) (v (B.D e))=0)
    (dp : 0<dot (v (B.D d)) (v (B.D d))) (ep : 0<dot (v (B.D e)) (v (B.D e)))
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (old : (P.cov i).pk.val=(fun u=> -(r*(P.cov j).pk.val u)))
    (kz : (P.cov k).pk.weight=0) (c : R) (cp : 0<c) (cx : (P.cov k).pk.val=(fun u=> -(c*v (B.D d) u)))
    (hd : dot (v (B.D d)) R0.x=0) (yd : ∀ a,dot (v (B.D d)) (y a)=0) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
      Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  obtain ⟨H1⟩ := R0.retained_after_one_guard_packet d K0 sp kz c cp cx
  rcases H1.line_routes ki kj rank hb qd yl sp e de ort dp ep hd yd iz jz r rp old with win|⟨br,zf⟩
  · exact Or.inl win
  · rcases br with ⟨h0,⟨c₁,p₁,eq₁⟩,zk⟩|⟨k0,⟨c₁,p₁,eq₁⟩,za⟩
    · exact Or.inr (H1.repeated_retained_absorbs_last ki kj rank qd K0 sp yl e de ort dp ep iz jz r rp old
        h0 c₁ p₁ eq₁ zk zf)
    · exact Or.inr (H1.head_absorbs_last oldG ki kj rank qd yl K0 sp e de ort dp ep kz c cp cx
        k0 c₁ p₁ eq₁ za zf)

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
