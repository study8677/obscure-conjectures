import AWGNFourteenthRankThreeMixedThenPureTwoGuardsComplete
import AWGNFourteenthRankThreeInitialPurePairReduceToOneActivatedPair
import AWGNFourteenthPureGuardPlaneComplete
import AWGNFourteenthRankThreeMixedThenPureTwoGuardsUntilPairs

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_pure_pair_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j : Fin B.q) (ij : i≠j)
    (k : Fin B.q) (ki : k≠i) (kj : k≠j) (hb : B.b=3)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : (B.k i+B.k j)+B.k k=3)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*(P.cov j).pk.val a=0)
    (qg : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0) :
    Nonempty (DependentSizedSubtargetWitness (2+B.b) (fun D=>D∈base) Z B.F (2+(B.b+f)-3)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) := by
  have choose (d : Fin B.b) : ∃ G : Fin 2→Fin B.b,Function.Injective G ∧ ∀ t,G t≠d := by
    have h : ∀ (b : Nat),b=3→∀ d : Fin b,∃ p q : Fin b,p≠q ∧ p≠d ∧ q≠d := by
      intro b h
      subst b
      decide
    obtain ⟨p,q,pq,pd,qd⟩ := h B.b hb d
    exact ⟨twoRetainedOwners p q,twoRetainedOwners_injective pq,
      fun t=>Fin.cases (motive:=fun t=>twoRetainedOwners p q t≠d) pd (fun _=>qd) t⟩
  rcases B.rank_three_initial_pure_pair_reduce_to_one_activated_pair i j ij k ki kj hb P y yl K0 sp rank iz jz u up ab qg with
    w|w|w|w|⟨H,σ,ss,X,d,xz,r,rp,rel,gk,gg,gy⟩|⟨d,kz,r,rp,rel,gg⟩
  · exact Or.inl w
  · exact Or.inr (Or.inl w)
  · exact Or.inr (Or.inr (Or.inl w))
  · exact Or.inr (Or.inr (Or.inr (Or.inl w)))
  · obtain ⟨G,Gi,gd⟩ := choose d
    rcases B.rank_three_pure_then_head_guard_plane_complete i j k ij ki kj d G Gi gd P K0 sp y yl rank
      H σ ss X xz r rp rel iz jz u up ab qg gk (fun a=>gg _ (gd a)) gy with w|w|w|w
    · exact Or.inr (Or.inr (Or.inr (Or.inr w)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl w)))
    · exact Or.inr (Or.inl w)
    · exact Or.inr (Or.inr (Or.inl w))
  · obtain ⟨G,Gi,gd⟩ := choose d
    obtain ⟨H⟩ := B.low_one_guard_initial_activation k i ki d P kz r rp rel K0 sp y yl
    obtain ⟨σ,ss,⟨X⟩⟩ := H.stage.compactOn_some P.WL H.mem H.inj sp ω v P.iw P.iv
    have dg a := gg (G a) (gd a)
    rcases B.rank_three_mixed_then_pure_two_guards_complete k i i j ki kj ij d G Gi gd
      P y yl H K0 sp (by omega) σ ss X kz r rp rel iz jz u up ab (fun a=>qg (G a)) dg with w|w|v
    · exact Or.inr (Or.inr (Or.inr (Or.inr w)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl w)))
    · exact Or.inr (Or.inr (Or.inl v))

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
