import AWGNFourteenthRankFourMixedDisjointTriangleDispatch
import AWGNFourteenthThreeRetainedTailPick

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

private theorem mixed_pair_three_remaining_rank_four {q : Nat} (hq : q=4) (i : Fin q) :
    ∃ k l r,k≠i ∧ l≠i ∧ r≠i ∧ k≠l ∧ k≠r ∧ l≠r := by
  subst q
  exact (by decide : ∀ i : Fin 4,∃ k l r,k≠i ∧ l≠i ∧ r≠i ∧ k≠l ∧ k≠r ∧ l≠r) i

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_initial_mixed_pair_until_history_triangle {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i : Fin B.q) (d : Fin B.b)
    (hq : B.q=4) (ha : B.a=4) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    ∃ (I : Fin 3→Fin B.q) (_Ii : Function.Injective I) (_hi : ∀ a,I a≠i)
      (H : LowOneGuardInitialActivationSevenResidual B i (I 0) d P y)
      (σ : Nat→Nat) (_ss : AwgnBisection.StrictSteps σ) (X : HistoricalCompactOn H.stage P.W0 ω v σ),
      let p := (Fin.cases X.val (fun k=>(P.cov (I k)).pk.val) : Fin 4→Fin (n+7)→R)
      let g := (Fin.cases X.weight (fun k=>(P.cov (I k)).pk.weight) : Fin 4→R)
      ∃ (a : Nat) (J : Fin (a+1)→Fin 4) (c : Fin (a+1)→R),
        1≤a ∧ a≤2 ∧ (a=2→∃ i,J i=0) ∧ Function.Injective J ∧
        (∀ i,g (J i)=0) ∧ (∀ i,0<c i) ∧
        coordinates (fun i=>p (J i)) c=(fun _=>0) ∧
        (∀ j,CoordinateIndependent (fun i=>p (J (omitFamilyIndex j i)))) ∧
        (∀ j,(∀ i,J i≠j)→∀ i,dot (p (J i)) (p j)=0) ∧
        (∀ j i,dot (p (J i)) (y j)=0) := by
  obtain ⟨j,k,l,ji,ki,li,jk,jl,kl⟩ := mixed_pair_three_remaining_rank_four hq i
  let J := threeRetainedOwners j k l
  let pick := threeRetainedTailPick B.k j k l
  have Ji := threeRetainedOwners_injective jk jl kl
  have hi a : J a≠i := Fin.cases (motive:=fun a=>J a≠i) ji
    (Fin.cases (motive:=fun a=>J a.succ≠i) ki (fun _=>li)) a
  have ti := B.three_retained_tail_pick_independent j k l jk jl kl
  have rank := (B.four_tail_rank_exact hq count i j k l (Ne.symm ji) (Ne.symm ki) (Ne.symm li) jk jl kl).trans ha
  rcases B.rank_four_mixed_pair_covers_plane i d J Ji hi pick ti P y yl K0 sp (by omega) iz u up ab with
    direct|⟨H,σ,ss,X,a,I,c,lo,upA,Ii,Iz,cp,cz,bi,ext,fy⟩
  · exact Or.inl (by simpa only [show 4+f-2=2+f by omega] using direct)
  · classical
    by_cases A : a=2
    · subst a
      by_cases I0 : ∃ k,I k=0
      · exact Or.inr (Or.inr ⟨J,Ji,hi,H,σ,ss,X,2,I,c,lo,upA,fun _=>I0,Ii,Iz,cp,cz,bi,ext,fy⟩)
      · exact Or.inr (Or.inl (B.rank_four_mixed_disjoint_triangle_dispatch i (J 0) d hq ha count
          J Ji hi P K0 sp y yl H σ ss X iz u up ab I Ii (fun k eq=>I0 ⟨k,eq⟩) c cp Iz cz))
    · exact Or.inr (Or.inr ⟨J,Ji,hi,H,σ,ss,X,a,I,c,lo,upA,fun h=>(A h).elim,Ii,Iz,cp,cz,bi,ext,fy⟩)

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
