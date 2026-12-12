import AWGNFourteenthSecondPairAfterMixedRouting
import AWGNFourteenthThreeRetainedTailPick

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot)

private theorem mixed_pair_three_remaining {q : Nat} (hq : q=4) (i : Fin q) :
    ∃ k l r,k≠i ∧ l≠i ∧ r≠i ∧ k≠l ∧ k≠r ∧ l≠r := by
  subst q
  exact (by decide : ∀ i : Fin 4,∃ k l r,k≠i ∧ l≠i ∧ r≠i ∧ k≠l ∧ k≠r ∧ l≠r) i

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_five_initial_mixed_pair_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i : Fin B.q) (d : Fin B.b)
    (hq : B.q=4) (ha : B.a=5) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  obtain ⟨j,k,l,ji,ki,li,jk,jl,kl⟩ := mixed_pair_three_remaining hq i
  let J := threeRetainedOwners j k l
  let pick := threeRetainedTailPick B.k j k l
  have Ji := threeRetainedOwners_injective jk jl kl
  have hi a : J a≠i := Fin.cases (motive:=fun a=>J a≠i) ji
    (Fin.cases (motive:=fun a=>J a.succ≠i) ki (fun _=>li)) a
  have ti := B.three_retained_tail_pick_independent j k l jk jl kl
  have rank := (B.four_tail_rank_exact hq count i j k l (Ne.symm ji) (Ne.symm ki) (Ne.symm li) jk jl kl).trans ha
  rcases B.rank_five_mixed_pair_covers_line i d J Ji hi pick ti P y yl K0 sp (by omega) iz u up ab with
    direct|⟨H,σ,ss,X,a,b,an,az,bz,t,tp,rel,ext,fy⟩
  · exact Or.inl (by simpa only [show 4+f-1=3+f by omega] using direct)
  · exact Or.inr (B.second_pair_after_mixed_route i hq ha count J Ji hi P y yl K0 sp
      d iz u up ab H σ ss X a b an az bz t tp rel ext fy)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
