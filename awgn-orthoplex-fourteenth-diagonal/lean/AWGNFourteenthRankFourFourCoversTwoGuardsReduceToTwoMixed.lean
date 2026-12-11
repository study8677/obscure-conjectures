import AWGNFourteenthRankFourFourCoversTwoGuardsInitialPairs
import AWGNFourteenthRankFourPurePairUntilDisjointSecondPairs
import AWGNFourteenthRankFourMixedThreeCoversReduceToTwoMixed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)

set_option maxHeartbeats 20000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_four_covers_two_guards_reduce_to_two_mixed {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=4) (hb : B.b=2) (ha : B.a=4) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 5 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) ∨
    ∃ i j : Fin B.q,∃ d g : Fin B.b,j≠i ∧ g≠d ∧ (P.cov i).pk.weight=0 ∧ (P.cov j).pk.weight=0 ∧
      ∃ r u : R,0<r ∧ 0<u ∧ (∀ a,(P.cov i).pk.val a+r*v (B.D d) a=0) ∧
      (∀ a,(P.cov j).pk.val a+u*v (B.D g) a=0) := by
  have solve (i : Fin B.q) (d g : Fin B.b) (gd : g≠d)
      (iz : (P.cov i).pk.weight=0) (r : R) (rp : 0<r)
      (ab : ∀ a,(P.cov i).pk.val a+r*v (B.D d) a=0) (gg : dot (v (B.D d)) (v (B.D g))=0) :
      Nonempty (DependentSizedSubtargetWitness 5 (fun D=>D∈base) Z B.F (3+f)) ∨
      Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
      Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) ∨
      ∃ i j : Fin B.q,∃ d g : Fin B.b,j≠i ∧ g≠d ∧ (P.cov i).pk.weight=0 ∧ (P.cov j).pk.weight=0 ∧
        ∃ r u : R,0<r ∧ 0<u ∧ (∀ a,(P.cov i).pk.val a+r*v (B.D d) a=0) ∧
        (∀ a,(P.cov j).pk.val a+u*v (B.D g) a=0) := by
    rcases B.rank_four_mixed_three_covers_reduce_to_two_mixed hq ha count i d g gd P K0 sp y yl iz r rp ab gg with
      win|win|win|⟨j,ji,jz,u,up,jEq⟩
    · exact Or.inl win
    · exact Or.inr (Or.inl win)
    · exact Or.inr (Or.inr (Or.inl win))
    · exact Or.inr (Or.inr (Or.inr ⟨i,j,d,g,ji,gd,iz,jz,r,u,rp,up,ab,jEq⟩))
  rcases B.rank_four_four_covers_two_guards_initial_pairs hq hb ha count P K0 sp y yl with
    win|win|win|⟨i,j,ij,iz,jz,r,rp,opp,qg⟩|⟨i,d,iz,r,rp,opp,gp⟩
  · exact Or.inl win
  · exact Or.inr (Or.inr (Or.inl win))
  · exact Or.inr (Or.inr (Or.inr (Or.inl win)))
  · rcases B.rank_four_pure_pair_two_covers_two_guards_until_disjoint_second_pairs i j ij hq hb ha count P y yl
      K0 sp iz jz r rp opp qg with win|win|win|⟨k,d,g,gd,kz,u,up,keq,gg⟩
    · exact Or.inr (Or.inl win)
    · exact Or.inr (Or.inr (Or.inl win))
    · exact Or.inr (Or.inr (Or.inr (Or.inl win)))
    · exact Or.inr (solve k d g gd kz u up keq gg)
  · obtain ⟨x,xe⟩ := (by decide : ∀ x : Fin 2,∃ y : Fin 2,y≠x) (Fin.cast hb d)
    let g : Fin B.b := Fin.cast hb.symm x
    have gd : g≠d := fun h=>xe (Fin.ext (congrArg (fun a : Fin B.b=>a.val) h))
    exact Or.inr (solve i d g gd iz r rp opp (gp g gd).2)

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
