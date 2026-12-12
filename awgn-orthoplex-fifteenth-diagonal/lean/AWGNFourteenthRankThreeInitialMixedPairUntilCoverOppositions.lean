import AWGNFourteenthRankThreeInitialMixedPairUntilHistoryOrGuard
import AWGNFourteenthRankThreeMixedThenHeadGuardPlaneComplete

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_mixed_pair_until_cover_oppositions {m n f h : Nat}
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
        ∃ a : Fin 3,∃ b : Fin 5,(Fin.castAdd 2 a).val<b.val ∧ ((a=0∧b.val<3)∨(a≠0∧3≤b.val)) ∧ g a=0 ∧ W b=0 ∧
          ∃ r : R,0<r ∧ (∀ j,p a j+r*A b j=0) ∧
            (∀ j,j≠Fin.castAdd 2 a→j≠b→dot (p a) (A j)=0 ∧ dot (A b) (A j)=0) ∧
            (∀ j,dot (p a) (y j)=0 ∧ dot (A b) (y j)=0) := by
  rcases B.rank_three_initial_mixed_pair_until_history_or_guard i d G Gi ed k l ki li kl P y yl K0 sp
    rank iz u up ab dg with w|w|w|w|w|⟨H,σ,ss,X,a,b,ord,e,az,bz,r,rp,opp,ext,fy⟩
  · exact Or.inl w
  · exact Or.inr (Or.inl w)
  · exact Or.inr (Or.inr (Or.inl w))
  · exact Or.inr (Or.inr (Or.inr (Or.inl w)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl w))))
  · by_cases ha : a=0
    · subst a
      by_cases hb : b.val<3
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨H,σ,ss,X,0,b,ord,Or.inl ⟨rfl,hb⟩,az,bz,r,rp,opp,ext,fy⟩))))
      · have h : ∃ t : Fin 2,b=Fin.natAdd 3 t := by
          have hb':=b.isLt
          have z : b.val=3∨b.val=4 := by omega
          rcases z with z|z
          · exact ⟨0,Fin.ext z⟩
          · exact ⟨1,Fin.ext z⟩
        obtain ⟨t,rfl⟩ := h
        obtain ⟨t',ht⟩ := (by decide : ∀ t : Fin 2,∃ u,u≠t) t
        have rel x : X.val x+r*v (B.D (G t)) x=0 := by
          have h := opp x
          simp only [Fin.addCases_right] at h
          exact h
        have gy a : dot (v (B.D (G t))) (y a)=0 := by
          have h := (fy a).2
          simp only [Fin.addCases_right] at h
          exact h
        have sep (j : Fin 3) (hj : j≠0) : (Fin.castAdd 2 j : Fin 5)≠Fin.castAdd 2 (0:Fin 3) :=
          fun e=>hj (Fin.ext (congrArg (fun a : Fin 5=>a.val) e))
        have out (j : Fin 3) : (Fin.castAdd 2 j : Fin 5)≠Fin.natAdd 3 t := fun e=>by
          have h := congrArg (fun a : Fin 5=>a.val) e
          change j.val=3+t.val at h
          have hi:=j.isLt
          omega
        have gk : dot (v (B.D (G t))) (P.cov k).pk.val=0 := by
          have h := (ext (Fin.castAdd 2 (1:Fin 3)) (sep 1 (by decide)) (out 1)).2
          simp only [Fin.addCases_left,Fin.addCases_right] at h
          exact h
        have gl : dot (v (B.D (G t))) (P.cov l).pk.val=0 := by
          have h := (ext (Fin.castAdd 2 (2:Fin 3)) (sep 2 (by decide)) (out 2)).2
          simp only [Fin.addCases_left,Fin.addCases_right] at h
          exact h
        have gg : dot (v (B.D (G t))) (v (B.D (G t')))=0 := by
          have a0 : (Fin.natAdd 3 t' : Fin 5)≠Fin.castAdd 2 (0:Fin 3) := by
            intro h;have e:=congrArg Fin.val h;change 3+t'.val=0 at e;omega
          have b0 : (Fin.natAdd 3 t' : Fin 5)≠Fin.natAdd 3 t := by
            intro h;have e:=congrArg Fin.val h;change 3+t'.val=3+t.val at e;exact ht (Fin.ext (by omega))
          simpa only [Fin.addCases_right] using (ext (Fin.natAdd 3 t') a0 b0).2
        rcases B.rank_three_mixed_then_head_guard_plane_complete i k k l ki li kl d (G t) (G t')
          (ed t) (ed t') (fun h=>ht (Gi h)) P K0 sp y yl rank H σ ss X az r rp rel iz u up ab
          (dg t) gk gl gy (dg t') gg with w|w|w|w
        · exact Or.inr (Or.inr (Or.inr (Or.inl w)))
        · exact Or.inr (Or.inl w)
        · exact Or.inr (Or.inr (Or.inl w))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl w))))
    · have hb : 3≤b.val := e.resolve_left ha
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨H,σ,ss,X,a,b,ord,Or.inr ⟨ha,hb⟩,az,bz,r,rp,opp,ext,fy⟩))))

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
