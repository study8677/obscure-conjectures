import AWGNFourteenthHeightNineThreeCoversTwoGuardsTetrahedronRoute
import AWGNFourteenthRankThreeTetrahedronAtMostOneExteriorGuard
import AWGNFourteenthRankThreeThreeCoversThreeGuardsInitialSupports
import AWGNFourteenthHeightNineThreeCoversFullGuardTetrahedron
import AWGNFourteenthHeightNineThreeCoversThreeGuardsFullCircuit
import AWGNFourteenthThreeTailGuardCompact
import AWGNAppendGuardFamilySizedWitness

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 20000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_three_covers_three_guards_until_triangles {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (hb : B.b=3) (ha : B.a=3) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let V : Fin (B.q+(B.b+f))→Fin (n+7)→R := Fin.addCases
      (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    let g : Fin (B.q+(B.b+f))→R := Fin.addCases
      (fun a=>(P.cov a).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    ∃ (a : Nat) (I : Fin (a+1)→Fin (B.q+(B.b+f))) (c : Fin (a+1)→R),
      1≤a ∧ a≤2 ∧ Function.Injective I ∧ (∀ j,g (I j)=0) ∧ (∀ j,0<c j) ∧
      coordinates (fun j=>V (I j)) c=(fun _=>0) ∧
      (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
      (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) := by
  intro V g
  rcases B.rank_three_three_covers_three_guards_initial_supports hq hb ha P sp y yl with
    win|⟨a,I,c,lo,hi,ii,iz,cp,cz,bas,ort,allG⟩
  · exact Or.inl win
  · by_cases e : a=4
    · subst a
      exact Or.inr (Or.inl (B.height_nine_three_covers_three_guards_full_circuit hq hb ha count P K0 sp y yl
        I c ii iz cp cz bas ort (allG rfl)))
    · classical
      by_cases e₃ : a=3
      · subst a
        by_cases G : ∀ d : Fin B.b,∃ j,I j=Fin.natAdd B.q (Fin.castAdd f d)
        · rcases B.height_nine_three_covers_full_guard_tetrahedron hq hb ha count P K0 sp y yl
            I c ii iz cp cz bas G with win|win
          · exact Or.inr (Or.inr (Or.inl win))
          · exact Or.inr (Or.inr (Or.inr (Or.inl win)))
        · rcases B.height_nine_three_covers_two_guards_tetrahedron_route hq hb ha count P K0 sp y yl
            I c ii iz cp cz bas ort G with win|win|win
          · exact Or.inr (Or.inr (Or.inl (by simpa only [Nat.add_comm f 2] using win)))
          · exact Or.inr (Or.inl win)
          · exact Or.inr (Or.inr (Or.inr (Or.inl win)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a,I,c,lo,by omega,ii,iz,cp,cz,bas,ort⟩)))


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
