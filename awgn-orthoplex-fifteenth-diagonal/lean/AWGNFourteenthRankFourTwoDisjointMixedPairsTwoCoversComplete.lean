import AWGNFourteenthRankFourTwoDisjointMixedPairsUntilCoverOpposition
import AWGNFourteenthRankFourTwoMixedFirstHistoryOpposesCover
import AWGNFourteenthRankFourTwoDisjointMixedAndPurePairs
import AWGNFourIndexedOpposedExterior

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_two_disjoint_mixed_pairs_two_covers_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i k m₀ m₁ : Fin B.q) (ik : i≠k) (d g : Fin B.b) (dg : d≠g)
    (mi : m₀≠i) (mk : m₀≠k) (ni : m₁≠i) (nk : m₁≠k) (mn : m₀≠m₁)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : (B.k i+B.k k)+(B.k m₀+B.k m₁)=4)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0)
    (kz : (P.cov k).pk.weight=0) (r : R) (rp : 0<r)
    (cd : ∀ a,(P.cov k).pk.val a+r*v (B.D g) a=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  rcases B.rank_four_two_disjoint_mixed_pairs_until_cover_opposition i k m₀ m₁ ik d g dg mi mk ni nk mn
    P y yl K0 sp rank iz u up ab kz r rp cd with win|win|⟨La,Ra,time,δ,ds,X,Y,next⟩
  · exact Or.inl win
  · exact Or.inr win
  · let I := twoRetainedOwners m₀ m₁
    let C : Fin 4→Fin (n+7)→R := Fin.cases X.val (Fin.cases Y.val (fun a=>(P.cov (I a)).pk.val))
    let w : Fin 4→R := Fin.cases X.weight (Fin.cases Y.weight (fun a=>(P.cov (I a)).pk.weight))
    have pack : ∃ i j : Fin 4,i≠j ∧ (2≤i.val ∨ 2≤j.val) ∧ CompactIndexedOpposedExterior C w y i j := next
    let Ra' := Ra.withExactScheduleSix La.σ time
    have nc t : La.σ t=Ra'.σ t := rfl
    let AX : HistoricalCompactOn (La.withExactScheduleSix Ra'.σ nc) P.W0 ω v δ := X
    have rank01 : (B.k i+B.k k)+(B.k m₁+B.k m₀)=4 := by omega
    have rank10 : (B.k k+B.k i)+(B.k m₀+B.k m₁)=4 := by omega
    have rank11 : (B.k k+B.k i)+(B.k m₁+B.k m₀)=4 := by omega
    apply Or.inr
    rcases four_indexed_opposed_exterior_cover_orient pack with h|h|h|h|h
    · obtain ⟨xz,pz,c,cp,eq,ext,fy⟩ := h
      exact B.rank_four_two_mixed_first_history_opposes_cover i k m₀ m₁ ik d g dg mi mk ni nk mn
        P y yl K0 sp rank iz u up ab kz r rp cd La Ra time δ ds X Y xz pz c cp eq
        (ext 1 (by decide) (by decide)).2 (ext 3 (by decide) (by decide)).2 (fun a=>(fy a).2)
    · obtain ⟨xz,pz,c,cp,eq,ext,fy⟩ := h
      exact B.rank_four_two_mixed_first_history_opposes_cover i k m₁ m₀ ik d g dg ni nk mi mk (Ne.symm mn)
        P y yl K0 sp rank01 iz u up ab kz r rp cd La Ra time δ ds X Y xz pz c cp eq
        (ext 1 (by decide) (by decide)).2 (ext 2 (by decide) (by decide)).2 (fun a=>(fy a).2)
    · obtain ⟨xz,pz,c,cp,eq,ext,fy⟩ := h
      exact B.rank_four_two_mixed_first_history_opposes_cover k i m₀ m₁ (Ne.symm ik) g d (Ne.symm dg) mk mi nk ni mn
        P y yl K0 sp rank10 kz r rp cd iz u up ab Ra' La nc δ ds Y AX xz pz c cp eq
        (ext 0 (by decide) (by decide)).2 (ext 3 (by decide) (by decide)).2 (fun a=>(fy a).2)
    · obtain ⟨xz,pz,c,cp,eq,ext,fy⟩ := h
      exact B.rank_four_two_mixed_first_history_opposes_cover k i m₁ m₀ (Ne.symm ik) g d (Ne.symm dg) nk ni mk mi (Ne.symm mn)
        P y yl K0 sp rank11 kz r rp cd iz u up ab Ra' La nc δ ds Y AX xz pz c cp eq
        (ext 0 (by decide) (by decide)).2 (ext 2 (by decide) (by decide)).2 (fun a=>(fy a).2)
    · obtain ⟨mz,nz,c,cp,eq,_,_⟩ := h
      exact B.rank_four_two_disjoint_mixed_and_pure_pairs i k m₀ m₁ ik d g dg mi mk ni nk mn
        P y yl K0 sp rank iz u up ab kz r rp cd mz nz c cp eq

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
