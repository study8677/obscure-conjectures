import AWGNFourteenthRankThreeThreeCoversThreeGuardsUntilInitialPairs
import AWGNFourteenthRankThreeInitialPurePairComplete
import AWGNFourteenthRankThreeInitialMixedPairComplete
import AWGNFourteenthThreeTailRankExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 20000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_three_covers_three_guards_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (hb : B.b=3) (ha : B.a=3) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 5 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  rcases B.rank_three_three_covers_three_guards_until_initial_pairs hq hb ha count P K0 sp y yl with
    w|w|w|w|w|⟨i,j,ij,iz,jz,u,up,opp,qg⟩|⟨i,d,iz,u,up,opp,ext⟩
  · exact Or.inl w
  · exact Or.inr (Or.inr (Or.inl w))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl w))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl w)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr w))))
  · have choose {q : Nat} (e : q=3) (i j : Fin q) : ∃ k : Fin q,k≠i∧k≠j := by
      subst q
      exact (by decide : ∀ i j : Fin 3, ∃ k : Fin 3,k≠i∧k≠j) i j
    obtain ⟨k,ki,kj⟩ := choose hq i j
    have rank := (B.three_tail_rank_exact count hq i j k ij (Ne.symm ki) (Ne.symm kj)).trans ha
    rcases B.rank_three_initial_pure_pair_complete i j ij k ki kj hb P y yl K0 sp rank iz jz u up opp qg with
      w|w|w|w|w
    · exact Or.inr (Or.inl (by simpa only [hb,show 2+(3+f)-3=2+f by omega] using w))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl w))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr w))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl w)))
    · exact Or.inr (Or.inr (Or.inl w))
  · have choose {q : Nat} (e : q=3) (i : Fin q) : ∃ j k : Fin q,j≠i∧k≠i∧j≠k := by
      subst q
      exact (by decide : ∀ i : Fin 3, ∃ j k : Fin 3,j≠i∧k≠i∧j≠k) i
    obtain ⟨k,l,ki,li,kl⟩ := choose hq i
    obtain ⟨a,b,ad,bd,ab⟩ := choose hb d
    let G := twoRetainedOwners a b
    have gd j : G j≠d := Fin.cases (motive:=fun j=>G j≠d) ad (fun _=>bd) j
    have rank := (B.three_tail_rank_exact count hq i k l (Ne.symm ki) (Ne.symm li) kl).trans ha
    rcases B.rank_three_initial_mixed_pair_complete i d G (twoRetainedOwners_injective ab) gd k l ki li kl
      P y yl K0 sp (by omega) iz u up opp (fun j=>(ext (G j) (gd j)).2) with w|w|w|w|w
    · exact Or.inr (Or.inl w)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl w))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr w))))
    · exact Or.inr (Or.inr (Or.inl w))
    · exact Or.inr (Or.inr (Or.inr (Or.inl w)))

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
