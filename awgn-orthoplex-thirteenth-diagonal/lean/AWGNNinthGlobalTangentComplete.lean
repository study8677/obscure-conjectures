import AWGNNinthToLastTwoPairsTwoRegular
import AWGNEighthWeightedTwoPairsTwoRegularComplete

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock countSites ConnectedUnitBlock orthogBlocks CoordinateIndependent)

set_option maxHeartbeats 5000000 in
theorem ninth_diagonal_tangent_lower {r : Nat} (hr : 5≤r)
    (X : Nat→Fin ((((((r+r)+1)+1)+1)+1)+1)→Fin ((((((r+2)+1)+1)+1)+1)+1)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    : ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
        orderedTangentEnergy φ (T t*T t) (X t) := by
  apply ninth_diagonal_reduce_to_last_two_pairs_two_regular hr X T K hT ht hk hu cap φ hφ0 hφ1
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg pairs w ω v w0 wl vl mass fin res
  obtain ⟨H,F,Hn,Fn,HS,FS,hz,fp,len,lo,hi,dep,y,gram,u,up,unit,nonac,LL,OO,CC,fo,Cnn,OOr,six,A,B,eq,a2,b2,dr⟩ := res
  have keep : countSites C.keptBlocks=r+3 := by
    have L := full.length_eq
    rw [AwgnFieldProjection.origin_flatten_length,List.length_finRange] at L
    have J := C.kept_summary.1
    omega
  have kEq : F.length+2=r-2 := by omega
  have H := weighted_eighth_two_pairs_two_regular_lower C full reg ho keep Z hZ U hU Up K hk Ucap
    w ω v w0 wl vl mass fin φ hφ0 hφ1 H F Hn Fn HS FS hz fp y u up gram nonac CC fo Cnn OOr A B eq a2 b2 dr
  simpa only [kEq] using H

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
