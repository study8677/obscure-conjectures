import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthRankFourThreeCoversTwoGuardsInitialPairs
import AWGNFourteenthRankFourMixedPairLoneGuardComplete

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)

set_option maxHeartbeats 20000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_three_covers_two_guards_until_pure_pair {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (hb : B.b=2) (ha : B.a=4) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let _V : Fin (B.q+(B.b+f))→Fin (n+7)→R := Fin.addCases
      (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    let _g : Fin (B.q+(B.b+f))→R := Fin.addCases
      (fun a=>(P.cov a).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    (∃ i j : Fin B.q,i≠j ∧ (P.cov i).pk.weight=0 ∧ (P.cov j).pk.weight=0 ∧
      ∃ u : R,0<u ∧ (∀ a,(P.cov i).pk.val a+u*(P.cov j).pk.val a=0) ∧
        ∀ d : Fin B.b,dot (P.cov j).pk.val (v (B.D d))=0) := by
  rcases B.rank_four_three_covers_two_guards_initial_pairs hq hb ha count P K0 sp y yl with
    win|win|win|win|pure|⟨i,g,iz,u,up,ab,gX⟩
  · exact Or.inl win
  · exact Or.inr (Or.inr (Or.inl win))
  · exact Or.inr (Or.inr (Or.inr (Or.inl win)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl win))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr pure))))
  · obtain ⟨x,hx⟩ := (by decide : ∀ x : Fin 2,∃ y : Fin 2,y≠x) (Fin.cast hb g)
    let d := Fin.cast hb.symm x
    have dg : d≠g := fun h=>hx (Fin.ext (congrArg (fun a : Fin B.b=>a.val) h))
    rcases B.rank_four_mixed_pair_lone_guard_complete i g d dg hq ha count P y yl K0 sp iz u up ab (gX d dg).2 with
      win|win|win|win
    · exact Or.inr (Or.inl win)
    · exact Or.inr (Or.inr (Or.inl win))
    · exact Or.inr (Or.inr (Or.inr (Or.inl win)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl win))))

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
