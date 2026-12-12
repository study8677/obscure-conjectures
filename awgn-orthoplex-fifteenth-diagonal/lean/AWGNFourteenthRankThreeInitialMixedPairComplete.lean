import AWGNFourteenthRankThreeTwoDisjointMixedPairsComplete
import AWGNFourteenthRankThreeInitialMixedPairUntilDisjointMixed
import AWGNFourteenthRankThreeTwoDisjointMixedPairsUntilPlanePairs

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_mixed_pair_complete {m n f h : Nat}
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
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) := by
  rcases B.rank_three_initial_mixed_pair_until_disjoint_mixed i d G Gi ed k l ki li kl P y yl K0 sp
    rank iz u up ab dg with w|w|w|w|w|⟨H,σ,ss,X,a,b,ord,⟨ha,hb⟩,az,bz,r,rp,opp,ext,fy⟩
  · exact Or.inl w
  · exact Or.inr (Or.inl w)
  · exact Or.inr (Or.inr (Or.inl w))
  · exact Or.inr (Or.inr (Or.inr (Or.inl w)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr w)))
  · have g : ∃ z : Fin 2,b=Fin.natAdd 3 z := by
      have h := b.isLt
      have e : b.val=3∨b.val=4 := by omega
      rcases e with e|e
      · exact ⟨0,Fin.ext e⟩
      · exact ⟨1,Fin.ext e⟩
    obtain ⟨z,rfl⟩ := g
    obtain ⟨z',zg⟩ := (by decide : ∀ a : Fin 2,∃ b,b≠a) z
    have oo : (Fin.natAdd 3 z' : Fin 5)≠Fin.castAdd 2 a := by
      intro h
      have e := congrArg Fin.val h
      change 3+z'.val=a.val at e
      have ah:=a.isLt
      omega
    have ou : (Fin.natAdd 3 z' : Fin 5)≠Fin.natAdd 3 z := by
      intro h
      have e := congrArg Fin.val h
      change 3+z'.val=3+z.val at e
      exact zg (Fin.ext (by omega))
    have gg : dot (v (B.D (G z))) (v (B.D (G z')))=0 := by
      simpa only [Fin.addCases_right] using (ext (Fin.natAdd 3 z') oo ou).2
    have emit (j c : Fin B.q) (ji : j≠i) (ci : c≠i) (cj : c≠j)
        (rank' : (B.k i+B.k j)+B.k c=3) (jz : (P.cov j).pk.weight=0)
        (rel : ∀ a,(P.cov j).pk.val a+r*v (B.D (G z)) a=0) :
        Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
        Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
        Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
        Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) := by
      exact B.rank_three_two_disjoint_mixed_pairs_complete i j c (Ne.symm ji) d (G z) (Ne.symm (ed z))
        ci cj (G z') (ed z') (fun h=>zg (Gi h)) P y yl K0 sp rank' iz u up ab jz r rp rel (dg z') gg
    rcases (by decide : ∀ a : Fin 3,a≠0→a=1∨a=2) a ha with rfl|rfl
    · have rel x : (P.cov k).pk.val x+r*v (B.D (G z)) x=0 := by
        have h:=opp x
        simp only [Fin.addCases_right] at h
        exact h
      rcases emit k l ki li (Ne.symm kl) (by omega) az rel with w|w|w|w
      · exact Or.inr (Or.inr (Or.inr (Or.inl w)))
      · exact Or.inr (Or.inl w)
      · exact Or.inr (Or.inr (Or.inl w))
      · exact Or.inr (Or.inr (Or.inr (Or.inr w)))
    · have rel x : (P.cov l).pk.val x+r*v (B.D (G z)) x=0 := by
        have h:=opp x
        simp only [Fin.addCases_right] at h
        exact h
      rcases emit l k li ki kl (by omega) az rel with w|w|w|w
      · exact Or.inr (Or.inr (Or.inr (Or.inl w)))
      · exact Or.inr (Or.inl w)
      · exact Or.inr (Or.inr (Or.inl w))
      · exact Or.inr (Or.inr (Or.inr (Or.inr w)))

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
