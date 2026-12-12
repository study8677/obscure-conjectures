import AWGNFourteenthRankThreeInitialTriangleComplete
import AWGNFourteenthRankThreeInitialPairNormalized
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
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_three_covers_three_guards_until_initial_pairs {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (hb : B.b=3) (ha : B.a=3) (count : base.length=h+f)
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
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    (∃ i j : Fin B.q,i≠j ∧ (P.cov i).pk.weight=0 ∧ (P.cov j).pk.weight=0 ∧
      ∃ u : R,0<u ∧ (∀ a,(P.cov i).pk.val a+u*(P.cov j).pk.val a=0) ∧
        (∀ d : Fin B.b,dot (P.cov j).pk.val (v (B.D d))=0)) ∨
    (∃ i : Fin B.q,∃ d : Fin B.b,(P.cov i).pk.weight=0 ∧ ∃ u : R,0<u ∧
      (∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0) ∧
        (∀ e : Fin B.b,e≠d→dot (P.cov i).pk.val (v (B.D e))=0 ∧ dot (v (B.D d)) (v (B.D e))=0)) := by
  intro V g
  rcases B.rank_three_three_covers_three_guards_until_triangles hq hb ha count P K0 sp y yl with
    win|win|win|win|⟨a,I,c,lo,hi,Ii,Iz,cp,cz,bas,ort⟩
  · exact Or.inl win
  · exact Or.inr (Or.inr (Or.inl win))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [Nat.add_comm f 2] using win))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl win))))
  · rcases (show a=1∨a=2 by omega) with rfl|rfl
    · have ne : I 0≠I 1 := fun e=>(by decide : (0:Fin 2)≠1) (Ii e)
      obtain ⟨u,up,rel⟩ := positive_two_support_opposed_ratio (fun a=>V (I a)) c cp cz
      have ex a (a0 : a≠I 0) (a1 : a≠I 1) : dot (V (I 0)) (V a)=0 ∧ dot (V (I 1)) (V a)=0 := by
        have h t : I t≠a := by
          rcases (by decide : ∀ t : Fin 2,t=0∨t=1) t with rfl|rfl
          · exact Ne.symm a0
          · exact Ne.symm a1
        exact ⟨ort a h 0,ort a h 1⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (B.rank_three_initial_pair_normalized
        P y (I 0) (I 1) ne (Iz 0) (Iz 1) u up rel ex)))))
    · rcases B.rank_three_initial_triangle_complete hq hb ha count P K0 sp y yl I Ii c cp Iz cz bas ort with
        win|win|win|win
      · exact Or.inr (Or.inl win)
      · exact Or.inr (Or.inr (Or.inr (Or.inl win)))
      · exact Or.inr (Or.inr (Or.inl win))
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
