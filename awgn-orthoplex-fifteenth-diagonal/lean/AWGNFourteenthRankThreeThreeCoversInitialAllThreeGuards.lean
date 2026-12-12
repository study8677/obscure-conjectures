import AWGNFourteenthHistoryTwoCoversLineFullClosure
import AWGNFourteenthBothGuardsInitialBalance
import AWGNFourteenthThreeTailRankExact

namespace AwgnCompletion
local notation "R" => RatCompletion

private theorem rank_three_all_guards_remainder {q : Nat} (hq : q=3) (i : Fin q) :
    ∃ j k,j≠i ∧ k≠i ∧ j≠k := by
  subst q
  exact (by decide : ∀ i : Fin 3,∃ j k,j≠i ∧ k≠i ∧ j≠k) i

set_option maxHeartbeats 18000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_three_covers_initial_all_three_guards {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (hb : B.b=3) (ha : B.a=3) (count : base.length=h+f)
    (i : Fin B.q)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (iz : (P.cov i).pk.weight=0) (u : Fin B.b→R) (up : ∀ a,0<u a)
    (ab : (P.cov i).pk.val=(fun a=> -(AwgnFieldProjection.coordinates (fun d=>v (B.D d)) u a))) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  obtain ⟨j,k,ji,ki,jk⟩ := rank_three_all_guards_remainder hq i
  have rk := (B.three_tail_rank_exact count hq i j k (Ne.symm ji) (Ne.symm ki) jk).trans ha
  obtain ⟨H⟩ := B.low_all_guards_initial_activation i j (Ne.symm ji) P iz u up ab K0 sp y yl
  obtain ⟨Q⟩ := B.low_all_guards_initial_activation i k (Ne.symm ki) P iz u up ab K0 sp y yl
  let cast := Fin.cast (B.allSitesSuccLen i).symm
  exact B.history_two_covers_line_full_closure j k jk P K0 sp y yl (by omega)
    (H.stage.castSites (B.allSitesSuccLen i)) (fun a=>H.mem (cast a))
    (fun _ _ e=>Fin.ext (congrArg (fun a : Fin ((B.k i+1)+B.b)=>a.val) (H.inj e)))
    (fun a b=>H.jdis a (cast b)) (fun a b=>Q.jdis a (cast b)) (fun a b=>H.fdis a (cast b))
    H.pInd H.pW H.pY H.pTail Q.pTail H.pJ Q.pJ (by
      intro δ ds L Y _φ _fs _clk a
      let M := B.opposedSites j k
      have jM b c : B.A i b≠M c :=
        Fin.addCases (motive:=fun c=>B.A i b≠M c)
          (fun c=>by simpa only [M,opposedSites,Fin.addCases_left] using B.dis i j (Ne.symm ji) b c)
          (fun c=>by simpa only [M,opposedSites,Fin.addCases_right] using B.dis i k (Ne.symm ki) b c) c
      have dM d b : B.D d≠M b := Fin.addCases (motive:=fun b=>B.D d≠M b)
        (fun b=>by simpa only [M,opposedSites,Fin.addCases_left] using B.da d j b)
        (fun b=>by simpa only [M,opposedSites,Fin.addCases_right] using B.da d k b) b
      exact B.all_guards_historical_cross i P iz u up ab L δ ds Y jM dM sp a)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
