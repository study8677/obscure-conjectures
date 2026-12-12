import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNAlignedTwoHistoryArbitraryArityNoSpareLineSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.pure_four_pairs_two_opposed_histories_terminal
    {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {i j k l : Fin B.q} (ij : i≠j) (kl : k≠l)
    (ki : k≠i) (kj : k≠j) (li : l≠i) (lj : l≠j)
    (rank : (B.k i+B.k j)+(B.k k+B.k l)=4)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (kz : (P.cov k).pk.weight=0) (lz : (P.cov l).pk.weight=0)
    (r b : R) (rp : 0<r) (bp : 0<b)
    (old : ∀ u,(P.cov i).pk.val u+r*(P.cov j).pk.val u=0)
    (new : ∀ u,(P.cov k).pk.val u+b*(P.cov l).pk.val u=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  obtain ⟨H⟩ := B.pair_opposed_initial_blend i j ij P iz jz r rp old K0 sp y yl
  obtain ⟨J⟩ := B.pair_opposed_initial_blend k l kl P kz lz b bp new K0 sp y yl
  let A := B.opposedSites i j
  let C := B.opposedSites k l
  let q := (P.cov j).pk.val
  let z := (P.cov l).pk.val
  let E := B.opposedProbes i j q
  let G := B.opposedProbes k l z
  let L := H.stageAfter sp J.J
  let R₀ := J.stageAfter sp H.J
  have time t : R₀.σ t=L.σ t := by
    change t+H.J+J.J=t+J.J+H.J
    omega
  let R' := R₀.withExactScheduleSix L.σ time
  obtain ⟨σ,ss,⟨X⟩,⟨Y⟩⟩ := two_histories_compact_on_common_tail L R' P.WL H.mem H.inj J.mem J.inj sp ω v P.iw P.iv
  have sep (p : CentroidBlock m) (pi : ∀ a,p≠B.A i a) (pj : ∀ a,p≠B.A j a) a : p≠A a :=
    Fin.addCases (motive:=fun a=>p≠A a)
      (fun a=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using pi a)
      (fun a=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using pj a) a
  have sep' (p : CentroidBlock m) (pk : ∀ a,p≠B.A k a) (pl : ∀ a,p≠B.A l a) a : p≠C a :=
    Fin.addCases (motive:=fun a=>p≠C a)
      (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using pk a)
      (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using pl a) a
  have sk a := sep _ (B.dis k i ki a) (B.dis k j kj a)
  have sl a := sep _ (B.dis l i li a) (B.dis l j lj a)
  have si a := sep' _ (B.dis i k (Ne.symm ki) a) (B.dis i l (Ne.symm li) a)
  have sj a := sep' _ (B.dis j k (Ne.symm kj) a) (B.dis j l (Ne.symm lj) a)
  have ca a b : C a≠A b := Fin.addCases (motive:=fun a=>C a≠A b)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using sk a b)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using sl a b) a
  have GX := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P L σ ss X k l sk sl kz lz b bp new sp
  have EY := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P R' σ ss Y i j si sj iz jz r rp old sp
  have tailOther (u : Fin B.q) (ui : u≠i) (uj : u≠j) (n : Fin (B.k u)) (a : Fin (B.k i+B.k j)) :
      dot (E a.succ) (v (B.A u n.succ))=0 := Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.A u n.succ))=0)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left]
      using B.ao i u (Ne.symm ui) a.succ n.succ)
    (fun a=>by simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right]
      using B.ao j u (Ne.symm uj) a.succ n.succ) a
  have probeOr a b : dot (E a) (G b)=0 := by
    refine Fin.cases (motive:=fun b=>dot (E a) (G b)=0) ?_ ?_ b
    · change dot (E a) z=0
      exact H.pOther a l li lj
    · intro b
      refine Fin.cases (motive:=fun a=>dot (E a) (G b.succ)=0) ?_ ?_ a
      · change dot q (G b.succ)=0
        exact (dot_comm _ _).trans (J.pOther b.succ j (Ne.symm kj) (Ne.symm lj))
      · intro a
        refine Fin.addCases (motive:=fun b=>dot (E a.succ) (G b.succ)=0) ?_ ?_ b
        · intro n;simpa only [G,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left]
            using tailOther k ki kj n a
        · intro n;simpa only [G,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right]
            using tailOther l li lj n a
  let EG := joinVectors E G
  have jf (x : Fin (n+7)→R) (e : ∀ a,dot (E a) x=0) (g : ∀ a,dot (G a) x=0) (a : Fin (((B.k i+B.k j)+1)+((B.k k+B.k l)+1))) :
      dot (EG a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (EG a) x=0)
      (fun a=>by simpa only [EG,joinVectors,Fin.addCases_left] using e a)
      (fun a=>by simpa only [EG,joinVectors,Fin.addCases_right] using g a) a
  exact aligned_two_history_arbitrary_arity_no_spare_line_terminal_seven L R₀ time σ ss X Y
    (by omega) (by omega) H.mem J.mem H.inj J.inj ca B.F B.fm B.fi H.fdis J.fdis y yl (by omega)
    (AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd J.pInd probeOr)
    (fun u a=>(dot_comm _ _).trans (jf _ (fun a=>(dot_comm _ _).trans (H.pW u a)) (fun a=>(dot_comm _ _).trans (J.pW u a)) a))
    (jf _ X.orthE GX) (jf _ EY Y.orthE) (fun a u=>jf _ (fun a=>H.pY a u) (fun a=>J.pY a u) a)
    P.WL sp P.iw P.iv

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
