import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthRankThreeInitialOneCoverTwoGuardsPlane
import AWGNFourteenthRankThreeOneCoverTwoGuardsSecondTriangleDispatch
import AWGNFourteenthHistoryCoversPlaneWithGuard
import AWGNFourteenthLowSomeGuardsInitialActivation

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_one_cover_two_guards_until_secondary_pairs {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i : Fin B.q) (D : Fin 2→Fin B.b) (Di : Function.Injective D) (e : Fin B.b) (ed : ∀ a,D a≠e)
    (k l : Fin B.q) (ki : k≠i) (li : l≠i) (kl : k≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : B.k i+(B.k k+B.k l)=3)
    (iz : (P.cov i).pk.weight=0) (u : Fin 2→R) (up : ∀ a,0<u a)
    (ab : (P.cov i).pk.val=(fun a=> -(coordinates (fun j=>v (B.D (D j))) u a)))
    (dj : ∀ a k',dot (v (B.D (D a))) (P.cov (twoRetainedOwners k l k')).pk.val=0)
    (dy : ∀ a k,dot (v (B.D (D a))) (y k)=0)
    (dg : ∀ a,dot (v (B.D (D a))) (v (B.D e))=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) ∨
    ∃ H : LowSomeGuardsInitialActivationSevenResidual B i k D P y,
      ∃ σ : Nat→Nat,∃ _ss : AwgnBisection.StrictSteps σ,
        ∃ X : HistoricalCompactOn H.stage P.W0 ω v σ,
        let p := (Fin.cases X.val (fun k'=>(P.cov (twoRetainedOwners k l k')).pk.val) : Fin 3→Fin (n+7)→R)
        let g := (Fin.cases X.weight (fun k'=>(P.cov (twoRetainedOwners k l k')).pk.weight) : Fin 3→R)
        let V : Fin (3+(f+1))→Fin (n+7)→R := Fin.addCases p (Fin.cases (v (B.D e)) y)
        let wgt : Fin (3+(f+1))→R := Fin.addCases g (Fin.cases 0 (fun _ : Fin f=>1))
        ∃ (J : Fin 2→Fin (3+(f+1))) (c : Fin 2→R),Function.Injective J ∧
          (∀ i,wgt (J i)=0) ∧ (∀ i,0<c i) ∧
          coordinates (fun i=>V (J i)) c=(fun _=>0) ∧
          (∀ j,(∀ i,J i≠j)→∀ i,dot (V (J i)) (V j)=0) := by
  let I := twoRetainedOwners k l
  let pick := twoRetainedTailPick B.k k l
  have hi a : I a≠i := Fin.cases (motive:=fun a=>I a≠i) ki (fun _=>li) a
  rcases B.rank_three_initial_one_cover_two_guards_plane i D Di e ed I (twoRetainedOwners_injective kl) hi pick
    (B.two_retained_tail_pick_independent k l kl) P y yl K0 sp rank iz u up ab dj dy dg with
    win|⟨H,σ,ss,X,a,J,c,lo,hi,ii,iz',cp,cz,bas,ort,full⟩
  · exact Or.inl (by simpa only [show 3+f-1=2+f by omega] using win)
  · rcases (show a=1∨a=2 from by omega) with rfl|rfl
    · exact Or.inr (Or.inr (Or.inr ⟨H,σ,ss,X,J,c,ii,iz',cp,cz,ort⟩))
    · rcases B.rank_three_one_cover_two_guards_second_triangle_dispatch i k l ki li kl D Di e ed rank P K0 sp y yl
        H σ ss X iz u up ab dg (dj · 0) (dj · 1) dy J ii c cp iz' cz bas (full rfl) with win|win
      · exact Or.inr (Or.inl win)
      · exact Or.inr (Or.inr (Or.inl win))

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
