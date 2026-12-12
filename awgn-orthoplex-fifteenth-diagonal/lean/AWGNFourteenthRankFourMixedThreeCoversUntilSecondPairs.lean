import AWGNFourteenthRankFourMixedPairTwoCoversGuardPlane
import AWGNFourteenthRankFourMixedThreeCoversSecondTriangleDispatch
import AWGNFourteenthThreeRetainedTailPick
import AWGNFourteenthFourTailRankExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
open AwgnBisection (StrictSteps)

private theorem three_mixed_others {q : Nat} (hq : q=4) (i : Fin q) :
    ∃ j k l,j≠i ∧ k≠i ∧ l≠i ∧ j≠k ∧ j≠l ∧ k≠l := by
  subst q
  exact (by decide : ∀ i : Fin 4,∃ j k l,j≠i ∧ k≠i ∧ l≠i ∧ j≠k ∧ j≠l ∧ k≠l) i

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_mixed_three_covers_until_second_pairs {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=4) (ha : B.a=4) (count : base.length=h+f)
    (i : Fin B.q) (g d : Fin B.b) (dg : d≠g)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D g) a=0)
    (gg : dot (v (B.D g)) (v (B.D d))=0) :
    Nonempty (DependentSizedSubtargetWitness 5 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) ∨
    ∃ (I : Fin 3→Fin B.q),Function.Injective I ∧ (∀ a,I a≠i) ∧
      ∃ H : LowOneGuardInitialActivationSevenResidual B i (I 0) g P y,
        ∃ σ : Nat→Nat,∃ _ss : StrictSteps σ,∃ X : HistoricalCompactOn H.stage P.W0 ω v σ,
          let V : Fin (4+(f+1))→Fin (n+7)→R := Fin.addCases (Fin.cases X.val (fun a=>(P.cov (I a)).pk.val))
            (Fin.cases (v (B.D d)) y)
          let w : Fin (4+(f+1))→R := Fin.addCases (Fin.cases X.weight (fun a=>(P.cov (I a)).pk.weight))
            (Fin.cases 0 (fun _ : Fin f=>1))
          ∃ (J : Fin 2→Fin (4+(f+1))) (c : Fin 2→R),Function.Injective J ∧
            (∀ a,w (J a)=0) ∧ (∀ a,0<c a) ∧ coordinates (fun a=>V (J a)) c=(fun _=>0) ∧
            (∀ j,(∀ a,J a≠j)→∀ a,dot (V (J a)) (V j)=0) := by
  obtain ⟨j,k,l,ji,ki,li,jk,jl,kl⟩ := three_mixed_others hq i
  let I := threeRetainedOwners j k l
  let pick := threeRetainedTailPick B.k j k l
  have Ii := threeRetainedOwners_injective jk jl kl
  have ni a : I a≠i :=
    Fin.cases (motive:=fun a=>I a≠i) ji (Fin.cases (motive:=fun a=>I a.succ≠i) ki (fun _=>li)) a
  have rk := (B.four_tail_rank_exact hq count i j k l (Ne.symm ji) (Ne.symm ki) (Ne.symm li) jk jl kl).trans ha
  rcases B.rank_four_mixed_pair_two_covers_guard_plane i g d dg I Ii ni pick
    (B.three_retained_tail_pick_independent j k l jk jl kl) P y yl K0 sp (by omega)
    iz u up ab gg with win|⟨H,σ,ss,X,a,J,c,alo,ahi,Ji,wz,cp,cz,bas,ext,full⟩
  · exact Or.inl (by simpa only [show 4+f-1=3+f by omega] using win)
  · have eps : a=1∨a=2 := by omega
    rcases eps with rfl|rfl
    · exact Or.inr (Or.inr ⟨I,Ii,ni,H,σ,ss,X,J,c,Ji,wz,cp,cz,ext⟩)
    · exact Or.inr (Or.inl (B.rank_four_mixed_three_covers_second_triangle_dispatch hq ha count i g d dg
        I Ii ni P K0 sp y yl H σ ss X iz u up ab gg J Ji c cp wz cz bas (full rfl)))

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
