import AWGNFourteenthLowOpposedHistoricalBlendSevenResidual
import AWGNOneMacroHistorySolveSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 30000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.opposed_macros_any_guards_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=2) (small : h≤8)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j : Fin B.q) (ij : i≠j)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (opp : ∀ u,(P.cov i).pk.val u+r*(P.cov j).pk.val u=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    OneMacroTerminalSevenResidual base Z B.F (f+h-7) := by
  classical
  obtain ⟨H⟩ := B.pair_opposed_historical_blend i j ij P iz jz r rp opp K0 sp y yl
  let A := B.opposedSites i j
  let good := fun D=>D∈base
  let p := fun u=>(P.cov u).pk
  let E := B.opposedProbes i j (p j).val
  let D := B.D
  let V := fun d=>v (D d)
  let wD := fun t d=>compactSiteWeight (fun _ : Fin 1=>Z t (D d)) 0
  have vDL d : RealConverges (fun t=>wD t d) 0 := B.dz d ▸ P.iw _ (B.dm d)
  have dm d u : D d≠A u := Fin.addCases (motive:=fun u=>D d≠A u)
    (fun l=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.da d i l)
    (fun l=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.da d j l) u
  have pq a (wz : (p a).weight=0) d : dot (p a).val (V d)≤0 := by
    let U := fun t=>coordinates (fun u=>Z t (B.A a u)) ((p a).α t)
    let Q := fun t=>orthogonalResidual (fun u=>P.W t ((p a).p u)) ((p a).h t) (U t)
    let q := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
    exact normalized_relative_pair_score_nonpositive _ Q (fun t=>Z t (D d)) q (fun t=>wD t d) K 0 0 (p a).val (V d)
      (covering_simplex_external_relative (p a) _ (B.dm d) (B.da d a))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (wz ▸ (p a).weightL) (vDL d) (by rw [AwgnFieldToolkit.zero_mul]) (p a).valL (P.iv _ (B.dm d))
  have jD d : dot (p j).val (V d)=0 := by
    have X : (p i).val=(fun a=>(-r)*(p j).val a) := by funext a;have E:=opp a;grind only
    have Y := pq i iz d
    rw [X,dot_scale_left_real] at Y
    have Y' : r*(-dot (p j).val (V d))≤r*0 := by
      rwa [AwgnFieldToolkit.mul_zero,show r*(-dot (p j).val (V d))=(-r)*dot (p j).val (V d) from by grind only]
    have T := positive_scale_le_cancel rp Y'
    have L := pq j jz d
    grind only
  have E_D l d : dot (E l) (V d)=0 := by
    refine Fin.cases (motive:=fun l=>dot (E l) (V d)=0) (jD d) ?_ l
    intro l
    refine Fin.addCases (motive:=fun l=>dot (E l.succ) (V d)=0) ?_ ?_ l
    · intro u;simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,joinVectors,Fin.cases_succ,Fin.addCases_left,V,D] using B.ed i u.succ d
    · intro u;simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,joinVectors,Fin.cases_succ,Fin.addCases_right,V,D] using B.ed j u.succ d
  let e := (B.k i+B.k j)+1
  let k :=7-(e+B.b)
  have count := B.two_tail_count hq i j ij
  have hc := B.height_count
  have de : e+k+B.b=7 := by dsimp [e,k];omega
  have key : (1+f)-k=f+h-7 := by dsimp [e,k];omega
  let step : ActivatedSimplexGuards P.W Z P.o good s K P.H P.Q P.S P.G P.frame A E :=
    ⟨(fun t=>t+H.J),(fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) H.J),
      H.α,H.pos,H.mass,H.rate,H.probe,H.g,H.gp,H.van,H.room,H.hist,H.Cal,H.cL,H.cRoom⟩
  let state : OneMacroHistoryStateSevenResidual base P.W P.W0 Z P.o s K P.H P.Q P.S P.G P.frame ω v B.F y k B.b :=
    ⟨_,e,de,A,E,D,(by omega),H.mem,H.inj,H.fdis,B.dm,B.di,dm,B.df,B.dz,H.pInd,H.pW,E_D,H.pY,B.dd,B.doff,step⟩
  rw [←key]
  exact OneMacroHistoryStateSevenResidual.solve P.WL P.iv P.iw K0 sp B.fm yl B.b state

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
