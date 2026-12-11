import AWGNFourteenthRankThreeInitialMixedPairUntilSecondaryPairs
import AWGNMixedPairThreeSpaceShortPair
import AWGNFourteenthRankThreeInitialMixedPairUntilHistoricalTrianglesOrPairs
import AWGNFourteenthMixedPairHistoricalTwoGuardTriangle
import AWGNFourteenthMixedPairHistoricalCoverGuardTriangle

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_mixed_pair_opposition_only {m n f h : Nat}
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
        let D := fun a=>v (B.D (G a))
        let A : Fin 5→Fin (n+7)→R := Fin.addCases (motive:=fun _ : Fin (3+2)=>Fin (n+7)→R) p D
        let W : Fin 5→R := Fin.addCases (motive:=fun _ : Fin (3+2)=>R) g (fun _ : Fin 2=>0)
        ∃ a : Fin 3,∃ b : Fin 5,(Fin.castAdd 2 a).val<b.val ∧ g a=0 ∧ W b=0 ∧
          ∃ r : R,0<r ∧ (∀ j,p a j+r*A b j=0) ∧
            (∀ j,j≠Fin.castAdd 2 a→j≠b→dot (p a) (A j)=0 ∧ dot (A b) (A j)=0) ∧
            (∀ j,dot (p a) (y j)=0 ∧ dot (A b) (y j)=0) := by
  rcases B.rank_three_initial_mixed_pair_until_secondary_pairs i d G Gi ed k l ki li kl P y yl K0 sp
    rank iz u up ab dg with w|w|w|w|w|⟨H,σ,ss,X,J,c,Ji,jw,cp,dep,ind,ort⟩
  · exact Or.inl w
  · exact Or.inr (Or.inl w)
  · exact Or.inr (Or.inr (Or.inl w))
  · exact Or.inr (Or.inr (Or.inr (Or.inl w)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl w))))
  · have ig := independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd G Gi
    right; right; right; right; right
    exact ⟨H,σ,ss,X,mixed_pair_three_space_short_pair _ _ _ y ig J Ji c cp jw dep ind ort⟩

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
