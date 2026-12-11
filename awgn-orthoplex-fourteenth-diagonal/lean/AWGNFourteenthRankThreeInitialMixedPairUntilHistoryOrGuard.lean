import AWGNFourteenthRankThreeInitialMixedPairOppositionOnly
import AWGNFourteenthRankThreeMixedThenPureTwoGuardsComplete

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_mixed_pair_until_history_or_guard {m n f h : Nat}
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
        ∃ a : Fin 3,∃ b : Fin 5,(Fin.castAdd 2 a).val<b.val ∧ (a=0∨3≤b.val) ∧ g a=0 ∧ W b=0 ∧
          ∃ r : R,0<r ∧ (∀ j,p a j+r*A b j=0) ∧
            (∀ j,j≠Fin.castAdd 2 a→j≠b→dot (p a) (A j)=0 ∧ dot (A b) (A j)=0) ∧
            (∀ j,dot (p a) (y j)=0 ∧ dot (A b) (y j)=0) := by
  rcases B.rank_three_initial_mixed_pair_opposition_only i d G Gi ed k l ki li kl P y yl K0 sp
    rank iz u up ab dg with w|w|w|w|w|⟨H,σ,ss,X,a,b,ord,az,bz,r,rp,opp,ext,fy⟩
  · exact Or.inl w
  · exact Or.inr (Or.inl w)
  · exact Or.inr (Or.inr (Or.inl w))
  · exact Or.inr (Or.inr (Or.inr (Or.inl w)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl w))))
  · by_cases e : a=0 ∨ 3≤b.val
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨H,σ,ss,X,a,b,ord,e,az,bz,r,rp,opp,ext,fy⟩))))
    · have na : a≠0 := fun h=>e (Or.inl h)
      have nb : ¬ 3≤b.val := fun h=>e (Or.inr h)
      have elim : ∀ (a : Fin 3) (b : Fin 5),a≠0→¬ 3≤b.val→a.val<b.val→a=1∧b=2 := by decide
      obtain ⟨rfl,rfl⟩ := elim a b na nb ord
      have lg (a : Fin 2) : dot (P.cov l).pk.val (v (B.D (G a)))=0 := by
        have out : (Fin.natAdd 3 a : Fin 5)≠(1:Fin 5) := by
          intro e;have h:=congrArg Fin.val e;change 3+a.val=1 at h;omega
        have out' : (Fin.natAdd 3 a : Fin 5)≠(2:Fin 5) := by
          intro e;have h:=congrArg Fin.val e;change 3+a.val=2 at h;omega
        have h := (ext (Fin.natAdd 3 a) out out').2
        simp only [Fin.addCases_right] at h
        exact h
      rcases B.rank_three_mixed_then_pure_two_guards_complete i k k l (Ne.symm ki) (Ne.symm li) kl d G Gi ed
        P y yl H K0 sp rank σ ss X iz u up ab az bz r rp opp lg dg with w|w|w
      · exact Or.inr (Or.inr (Or.inr (Or.inl w)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl w))))
      · exact Or.inr (Or.inr (Or.inl w))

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
