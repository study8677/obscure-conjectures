import AWGNFourteenthAfterHeightTenFourCoversTwoGuards
import AWGNFourteenthRankThreeThreeCoversThreeGuardsComplete
namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnBisection (StrictSteps)
open AwgnFieldProjection (dot OriginData IndexedRank VectorBlock ConnectedUnitBlock orthogBlocks CoordinateIndependent countSites)

private theorem h9threeThreeCount (r h f : Nat) (hr : 5≤r) (hh : h=9) (fa : 2+f=r-2) :
    r+5=h+f := by omega

private theorem h9threeThreeTailRank (a b q h : Nat) (hc : a+b+q=h) (hq : q=3) (hb : b=3) (hh : h=9) :
    a=3 := by omega

set_option maxHeartbeats 13000000 in
theorem fourteenth_diagonal_reduce_after_height_nine_three_covers_three_guards {r : Nat} (hr : 5≤r)
    (X : Nat→Fin (r+r+10)→Fin (r+12)→R) (T : Nat→R) (K : R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hu : ∀ t i,dot (X t i) (X t i)=1)
    (cap : ∀ t i j,i≠j→(T t*T t)*dot (X t i) (X t j)≤K)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a)
    (remaining : ∀ (V : Fin (r+r+10)→Fin (r+12)→R)
      (Z : Nat→Fin (r+r+10)→Fin (r+12)→R)
      (U : Nat→R), DivergesPositively U → (∀ t,0<U t) →
      (∀ t i,dot (Z t i) (Z t i)=1) →
      (∀ t i j,i≠j→(U t*U t)*dot (Z t i) (Z t j)≤K) →
      (∀ i,dot (V i) (V i)=1) →
      (∀ i j,i≠j→dot (V i) (V j)≤0) →
      (∀ i j,RealConverges (fun t=>Z t i j) (V i j)) →
      ∀ (L : List (VectorBlock R (r+12))) (O : OriginData V L) (C : IndexedRank V O),
      O.flatten.Perm (List.finRange (r+r+10)) → L.Pairwise orthogBlocks →
      (∀ b∈L,ConnectedUnitBlock b) →
      C.singularCount=r+5 → C.regularBlocks=[] →
      (∀ B∈C.singularBlocks,B.count=2) →
      ∀ (w : Nat→CentroidBlock (r+r+10)→R) (ω : CentroidBlock (r+r+10)→R)
        (v : CentroidBlock (r+r+10)→Fin (r+12)→R),
        (∀ t D,0≤w t D)→(∀ D∈centroidBlocks C,RealConverges (fun t=>w t D) (ω D))→
        (∀ D∈centroidBlocks C,∀ j,RealConverges (fun t=>w t D*U t*D.center Z t j) (v D j))→
        (∀ D∈centroidBlocks C,ω D+coordSize (v D)=1)→
        (∀ D∈centroidBlocks C,0<ω D→∀ j,RealConverges (fun t=>U t*D.center Z t j) (v D j/ω D))→
        ∀ (h f : Nat), 7≤h → h≤10 → f+h-7=r-2 →
        ∀ (σ : Nat→Nat), StrictSteps σ →
        ∀ (B : FourteenthLowFamilyLabelsSevenResidual (n:=r+5) (f:=f) (centroidBlocks C) ω v h)
          (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈centroidBlocks C)
            (fun t=>centroidCodeScaled Z U (σ t)) (fun t=>(1:R)/U (σ t)) K B.A ω v B.l),
          B.dependent P → (h=2*B.q+B.b→∀ i,B.k i=1) → (h=11 → B.q=4 ∧ B.d=0 ∧ 1≤B.b ∧ B.b≤3) → ¬(h=B.q+7 ∧ B.b=2) → ¬(h=B.q+7 ∧ B.b=1) →
          (∀ i j,RealConverges (fun t=>centroidCodeScaled Z U (σ t) (B.F i) j) (v (B.F i) j/ω (B.F i))) →
          ¬(h≤8 ∧ B.q=2 ∧ B.b=0) →
          (h≤8 → B.q=2 → ¬∃ (i j : Fin B.q) (c : R),i≠j ∧
            (P.cov i).pk.weight=0 ∧ (P.cov j).pk.weight=0 ∧ 0<c ∧
            ∀ u,(P.cov i).pk.val u+c*(P.cov j).pk.val u=0) →
          (h≤8 → B.q=2 → B.b=1 →
            ∃ (i j : Fin B.q) (d : Fin B.b),i≠j ∧ h=8 ∧ B.k j=4 ∧
              ∃ H : LowOneGuardInitialActivationSevenResidual B i j d P (fun i j=>v (B.F i) j/ω (B.F i)),
                H.secondOpposed) →
          (h≤8 → B.q=2 → 2≤B.b →
            ¬∃ (i j : Fin B.q) (c : Fin B.b→R),i≠j ∧ (P.cov i).pk.weight=0 ∧
              (∀ k,0<c k) ∧ ∀ u,(P.cov i).pk.val u+
                AwgnFieldProjection.coordinates (fun k=>v (B.D k)) c u=0) →
          ¬(h=B.q+6 ∧ B.b=0) → ¬(h=7 ∧ B.q=3 ∧ B.b=0) →
          ¬(h=7 ∧ B.q=3 ∧ B.b=1) → ¬(h=7 ∧ B.q=2 ∧ B.b=2) →
          ¬(h=7 ∧ B.q=2 ∧ B.b=3) →
          ¬(h=8 ∧ B.q=2 ∧ B.b=1) →
          ¬(h=8 ∧ B.q=3 ∧ B.b=0) →
          ¬(h=8 ∧ B.q=2 ∧ B.b=2) →
          ¬(h=8 ∧ B.q=2 ∧ B.b=3) →
          ¬(h=8 ∧ B.q=2 ∧ B.b=4) →
          ¬(h=8 ∧ B.q=4 ∧ B.b=0) →
          ¬(h=8 ∧ B.q=3 ∧ B.b=2) → ¬(h=8 ∧ B.q=3 ∧ B.b=1) → ¬(h=9 ∧ B.q=4 ∧ B.b=0) → ¬(h=10 ∧ B.q=5 ∧ B.b=0) → ¬(h=10 ∧ B.q=4 ∧ B.b=1) → ¬(h=9 ∧ B.q=4 ∧ B.b=1) → ¬(h=9 ∧ B.q=3 ∧ B.b=1) → ¬(h=9 ∧ B.q=3 ∧ B.b=2) → ¬(h=10 ∧ B.q=4 ∧ B.b=2) → ¬(h=9 ∧ B.q=3 ∧ B.b=3) →
          ∃ τ : Nat→Nat,∀ ε:R,0<ε→∃ N,∀ t,N≤t→
            4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤
            orderedTangentEnergy φ (U (σ (τ t))*U (σ (τ t))) (Z (σ (τ t)))) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((r-2:Nat):R)*((r-2:Nat):R)-((r-2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (X t) := by
  refine fourteenth_diagonal_reduce_after_height_ten_four_covers_two_guards hr X T K hT ht hk hu cap φ hφ0 hφ1 ?_
  intro V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
    h f hl hi key σ ss B P dep pa h11 pref hit yL easy opp single allG pure nonPure npair twoGuard proper fiveSite pureThree h8two h8three h8four h8pairs doneTwo doneOne h9pureFour h10pureFive h10loneGuard h9loneGuard h9threeLoneGuard h9threeTwoGuard h10fourTwoGuard
  by_cases sh : h=9 ∧ B.q=3 ∧ B.b=3
  · obtain ⟨hh,hq,hb⟩ := sh
    have fa : 2+f=r-2 := by
      have ek : f+h-7=2+f := congrArg (fun h=>f+h-7) hh |>.trans (by omega)
      exact ek.symm.trans key
    let y := fun i j=>v (B.F i) j/ω (B.F i)
    have sp t : 0<(1:R)/U (σ t) := inverse_positive_of_positive _ (Up (σ t))
    have ha := h9threeThreeTailRank B.a B.b B.q h B.height_count hq hb hh
    have c0 := h9threeThreeCount r h f hr hh fa
    have count : (centroidBlocks C).length=h+f := (centroid_blocks_count C).trans (card.trans c0)
    rcases B.rank_three_three_covers_three_guards_complete hq hb ha count P hk sp y yL with W|W|W|W|W|two
    · obtain ⟨W⟩ := W
      have wb : 0<B.q+B.b+f := calc
        0 < 6+f := Nat.lt_of_lt_of_le (by decide : 0<6) (Nat.le_add_right 6 f)
        _ = B.q+B.b+f := by rw [hq,hb]
      have e := dependent_family_subtarget_energy W.arity wb C full reg ho
        (fun t=>Z (σ (W.σ t)))
        (fun i j=>limit_along_strict_steps _ _ (limit_along_strict_steps _ _ (hZ i j) σ ss) W.σ W.ss)
        (fun t=>U (σ (W.σ t))) W.A B.F W.ag B.fm W.af W.aa B.fi W.α W.ap W.am φ hφ0 hφ1 W.edges
      exact ⟨W.σ,by simpa only [fa] using e⟩
    · obtain ⟨W⟩ := W
      have e := dependent_family_subtarget_energy W.arity (Nat.lt_of_lt_of_le (by decide : 0<5) (Nat.le_add_right 5 f)) C full reg ho
        (fun t=>Z (σ (W.σ t)))
        (fun i j=>limit_along_strict_steps _ _ (limit_along_strict_steps _ _ (hZ i j) σ ss) W.σ W.ss)
        (fun t=>U (σ (W.σ t))) W.A B.F W.ag B.fm W.af W.aa B.fi W.α W.ap W.am φ hφ0 hφ1 W.edges
      exact ⟨W.σ,by simpa only [fa] using e⟩
    · obtain ⟨W⟩ := W
      have e := dependent_family_subtarget_energy W.arity (Nat.lt_of_lt_of_le (by decide : 0<4) (Nat.le_add_right 4 f)) C full reg ho
        (fun t=>Z (σ (W.σ t)))
        (fun i j=>limit_along_strict_steps _ _ (limit_along_strict_steps _ _ (hZ i j) σ ss) W.σ W.ss)
        (fun t=>U (σ (W.σ t))) W.A B.F W.ag B.fm W.af W.aa B.fi W.α W.ap W.am φ hφ0 hφ1 W.edges
      exact ⟨W.σ,by simpa only [fa] using e⟩
    · obtain ⟨W⟩ := W
      have e := dependent_family_subtarget_energy W.arity (Nat.lt_of_lt_of_le (by decide : 0<3) (Nat.le_add_right 3 f)) C full reg ho
        (fun t=>Z (σ (W.σ t)))
        (fun i j=>limit_along_strict_steps _ _ (limit_along_strict_steps _ _ (hZ i j) σ ss) W.σ W.ss)
        (fun t=>U (σ (W.σ t))) W.A B.F W.ag B.fm W.af W.aa B.fi W.α W.ap W.am φ hφ0 hφ1 W.edges
      exact ⟨W.σ,by simpa only [fa] using e⟩
    · obtain ⟨W⟩ := W
      have e := dependent_family_subtarget_energy W.arity (Nat.lt_of_lt_of_le (by decide : 0<2) (Nat.le_add_right 2 f)) C full reg ho
        (fun t=>Z (σ (W.σ t)))
        (fun i j=>limit_along_strict_steps _ _ (limit_along_strict_steps _ _ (hZ i j) σ ss) W.σ W.ss)
        (fun t=>U (σ (W.σ t))) W.A B.F W.ag B.fm W.af W.aa B.fi W.α W.ap W.am φ hφ0 hφ1 W.edges
      exact ⟨W.σ,by simpa only [fa] using e⟩
    · obtain ⟨two⟩ := two
      obtain ⟨τ,_ts,e⟩ := TwoMacroSubtargetWitness.tangent_energy C full reg ho (fun t=>Z (σ t))
        (fun i j=>limit_along_strict_steps _ _ (hZ i j) σ ss) (fun t=>U (σ t)) B.F B.fm B.fi two φ hφ0 hφ1
      exact ⟨τ,by simpa only [Nat.add_comm f 2,fa] using e⟩
  · exact remaining V Z U hU Up Uu Ucap vu vo hZ L O C full ho conn card reg allPairs w ω v w0 wl vl mass fin
      h f hl hi key σ ss B P dep pa h11 pref hit yL easy opp single allG pure nonPure npair twoGuard proper fiveSite pureThree h8two h8three h8four h8pairs doneTwo doneOne h9pureFour h10pureFive h10loneGuard h9loneGuard h9threeLoneGuard h9threeTwoGuard h10fourTwoGuard sh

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
