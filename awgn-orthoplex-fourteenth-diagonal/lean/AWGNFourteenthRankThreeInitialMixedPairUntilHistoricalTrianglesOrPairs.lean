import AWGNFourteenthMixedPairDisjointOneCoverTriangle
import AWGNFourteenthMixedPairDisjointTwoCoverTriangle

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_mixed_pair_until_historical_triangles_or_pairs {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i : Fin B.q) (d : Fin B.b) (G : Fin 2→Fin B.b) (Gi : Function.Injective G) (ed : ∀ a,G a≠d)
    (k l : Fin B.q) (ki : k≠i) (li : l≠i) (kl : k≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : B.k i+(B.k k+B.k l)=3)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0)
    (dg : ∀ a,dot (v (B.D d)) (v (B.D (G a)))=0) :
    Nonempty (DependentSizedSubtargetWitness 5 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    ∃ H : LowOneGuardInitialActivationSevenResidual B i k d P y,
      ∃ σ : Nat→Nat,∃ _ss : AwgnBisection.StrictSteps σ,
        ∃ X : HistoricalCompactOn H.stage P.W0 ω v σ,
        let p := (Fin.cases X.val (fun k'=>(P.cov (twoRetainedOwners k l k')).pk.val) : Fin 3→Fin (n+7)→R)
        let g := (Fin.cases X.weight (fun k'=>(P.cov (twoRetainedOwners k l k')).pk.weight) : Fin 3→R)
        let V : Fin (3+(2+f))→Fin (n+7)→R := Fin.addCases p (Fin.addCases (fun a=>v (B.D (G a))) y)
        let wgt : Fin (3+(2+f))→R := Fin.addCases g (Fin.addCases (fun _ : Fin 2=>(0:R)) (fun _ : Fin f=>1))
        (∃ (J : Fin 2→Fin (3+(2+f))) (c : Fin 2→R),
          Function.Injective J ∧ (∀ i,wgt (J i)=0) ∧ (∀ i,0<c i) ∧
          coordinates (fun i=>V (J i)) c=(fun _=>0) ∧
          (∀ j,CoordinateIndependent (fun i=>V (J (omitFamilyIndex j i)))) ∧
          (∀ j,(∀ i,J i≠j)→∀ i,dot (V (J i)) (V j)=0)) ∨
        mixedSecondaryTrianglePacket p (fun a=>v (B.D (G a))) g y
          (mixedSecondaryTriangleLabels 0 3 4) ∨
        (∃ j : Fin 3,∃ d : Fin 2,0<j.val ∧ mixedSecondaryTrianglePacket p (fun a=>v (B.D (G a))) g y
          (mixedSecondaryTriangleLabels 0 (Fin.castAdd 2 j) (Fin.natAdd 3 d))) := by
  rcases B.rank_three_initial_mixed_pair_normalize_secondary i d G Gi ed k l ki li kl P y yl K0 sp
    rank iz u up ab dg with w|w|w|⟨H,σ,ss,X,pp|⟨t,pk⟩|⟨a,b,j,aj,pk⟩⟩
  · exact Or.inl w
  · exact Or.inr (Or.inl w)
  · exact Or.inr (Or.inr (Or.inl w))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨H,σ,ss,X,Or.inl pp⟩))))
  · by_cases t0 : t=0
    · subst t
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨H,σ,ss,X,Or.inr (Or.inl pk)⟩))))
    · rcases B.mixed_pair_disjoint_one_cover_triangle i k l ki li kl d G Gi ed P y yl
        K0 sp rank iz u up ab dg H σ X t t0 pk with w|w|w
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [Nat.add_comm f 2] using w)))))
      · exact Or.inr (Or.inl w)
      · exact Or.inr (Or.inr (Or.inl w))
  · by_cases a0 : a=0
    · subst a
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨H,σ,ss,X,Or.inr (Or.inr ⟨b,j,aj,pk⟩)⟩))))
    · obtain ⟨ea,eb⟩ := (by decide : ∀ a b : Fin 3,a≠0→a.val<b.val→a=1∧b=2) a b a0 aj
      subst a;subst b
      rcases B.mixed_pair_disjoint_two_cover_triangle i k l ki li kl d G Gi ed P y yl
        K0 sp rank iz u up ab dg H σ X j pk with w|w|w|w
      · exact Or.inr (Or.inr (Or.inr (Or.inl w)))
      · exact Or.inr (Or.inl w)
      · exact Or.inr (Or.inr (Or.inl w))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl w))))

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
