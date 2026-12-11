import AWGNTwelfthRankThreeOpposedRemainingGuardLine
import AWGNOpposedHistoricalSponsorsNoReturn

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors finSum)

set_option maxHeartbeats 1100000 in
theorem TenthOpposedInitialBlendSixResidual.first_head_guard_compact_remaining_line {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} (H : TenthOpposedInitialBlendSixResidual B i j P y) {k : Fin B.q}
    (ki : k≠i) (kj : k≠j) (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (d e : Fin B.b) (de : d≠e) (ort : dot (v (B.D d)) (v (B.D e))=0)
    (dp : 0<dot (v (B.D d)) (v (B.D d)))
    {τ σ : Nat→Nat}
    {fr : PhysicalMixedFrameTail (fun t=>Z (τ t)) (fun t=>P.W (τ t)) P.o (fun D=>D∈base)
      (fun t=>s (τ t)) K P.H P.Q P.S P.G}
    {act : ActivatedSimplexGuards (fun t=>P.W (τ t)) (fun t=>Z (τ t)) P.o (fun D=>D∈base)
      (fun t=>s (τ t)) K P.H P.Q P.S P.G fr
      (Fin.addCases (B.opposedSites i j) (fun _ : Fin 1=>B.D d))
      (joinVectors (B.opposedProbes i j (P.cov j).pk.val) (fun _ : Fin 1=>v (B.D d)))}
    (Q : HistoricalCompactOn act P.W0 ω v σ) :
    ∃ c:R,c≤0 ∧ Q.val=(fun a=>c*v (B.D e) a) := by
  let A := B.opposedSites i j
  let M : Fin (((B.k i+1)+(B.k j+1))+1)→CentroidBlock m := Fin.addCases A (fun _ : Fin 1=>B.D d)
  have sep D (da : ∀ u,D≠A u) (dd : D≠B.D d) u : D≠M u :=
    Fin.addCases (motive:=fun u=>D≠M u)
      (fun a=>by simpa only [M,Fin.addCases_left] using da a)
      (fun _=>by simpa only [M,Fin.addCases_right] using dd) u
  have ck a b : B.A k a≠A b :=
    Fin.addCases (motive:=fun b=>B.A k a≠A b)
      (fun b=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using B.dis k i ki a b)
      (fun b=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using B.dis k j kj a b) b
  have ek b : B.D e≠A b :=
    Fin.addCases (motive:=fun b=>B.D e≠A b)
      (fun b=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using B.da e i b)
      (fun b=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using B.da e j b) b
  have cQ := Q.orthogonalPositiveCore (B.A k) (B.am k) (B.az k)
    (fun a=>sep _ (ck a) (Ne.symm (B.da d k a))) (B.l k) (B.lp k) (B.lz k)
  have eQ := Q.polar (B.D e) (B.dm e) (sep _ ek (fun h=>de (B.di h.symm))) (B.dz e)
  have ex a : dot (B.opposedProbes i j (P.cov j).pk.val a) Q.val=0 := by
    simpa only [joinVectors,Fin.addCases_left] using Q.orthE (Fin.castAdd 1 a)
  have dx : dot (v (B.D d)) Q.val=0 := by
    simpa only [joinVectors,Fin.addCases_right] using Q.orthE (Fin.natAdd ((B.k i+B.k j)+1) (0:Fin 1))
  exact H.remaining_guard_line_after_spend ki kj rank hb qd yl d e de ort dp Q.val Q.orthW ex cQ dx eQ

set_option maxHeartbeats 1400000 in
theorem TenthOpposedInitialBlendSixResidual.first_retained_guard_compact_remaining_line {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} (H : TenthOpposedInitialBlendSixResidual B i j P y) {k : Fin B.q}
    (ki : k≠i) (kj : k≠j) (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (d e : Fin B.b) (de : d≠e) (ort : dot (v (B.D d)) (v (B.D e))=0)
    (dp : 0<dot (v (B.D d)) (v (B.D d))) (sp : ∀ t,0<s t)
    {τ σ : Nat→Nat}
    {fr : PhysicalMixedFrameTail (fun t=>Z (τ t)) (fun t=>P.W (τ t)) P.o (fun D=>D∈base)
      (fun t=>s (τ t)) K P.H P.Q P.S P.G}
    {act : ActivatedSimplexGuards (fun t=>P.W (τ t)) (fun t=>Z (τ t)) P.o (fun D=>D∈base)
      (fun t=>s (τ t)) K P.H P.Q P.S P.G fr
      (Fin.addCases (B.A k) (fun _ : Fin 1=>B.D d))
      (joinVectors (fun u : Fin (B.k k)=>v (B.A k u.succ)) (fun _ : Fin 1=>v (B.D d)))}
    (Q : HistoricalCompactOn act P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (old : (P.cov i).pk.val=(fun u=> -(r*(P.cov j).pk.val u)))
    (ts : AwgnBisection.StrictSteps (fun t=>τ (act.σ (σ t)))) :
    ∃ c:R,c≤0 ∧ Q.val=(fun a=>c*v (B.D e) a) := by
  let M : Fin ((B.k k+1)+1)→CentroidBlock m := Fin.addCases (B.A k) (fun _ : Fin 1=>B.D d)
  have sep D (da : ∀ u,D≠B.A k u) (dd : D≠B.D d) u : D≠M u :=
    Fin.addCases (motive:=fun u=>D≠M u)
      (fun a=>by simpa only [M,Fin.addCases_left] using da a)
      (fun _=>by simpa only [M,Fin.addCases_right] using dd) u
  have si a : ∀ u,B.A i a≠M u := sep _ (B.dis i k (Ne.symm ki) a) (Ne.symm (B.da d i a))
  have sj a : ∀ u,B.A j a≠M u := sep _ (B.dis j k (Ne.symm kj) a) (Ne.symm (B.da d j a))
  let ray := (P.cov j).pk.val
  have opp : ray=(fun a=> -(1* -ray a)) := by funext a;grind only
  let plus := (HistoricalGuardSponsor.ofCover (P.cov i).pk (B.am i) sp ray r rp iz old).along (fun t=>τ (act.σ (σ t))) ts
  let minus := (HistoricalGuardSponsor.ofCover (P.cov j).pk (B.am j) sp (fun a=> -ray a) 1
    (by grind only) jz opp).along (fun t=>τ (act.σ (σ t))) ts
  have yR : dot ray Q.val=0 := Q.noReturnFromOpposedSponsors (fun t=>sp (τ t)) ray plus minus si sj
  have cI := Q.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) si (B.l i) (B.lp i) (B.lz i)
  have cJ := Q.orthogonalPositiveCore (B.A j) (B.am j) (B.az j) sj (B.l j) (B.lp j) (B.lz j)
  have ex a : dot (B.opposedProbes i j ray a) Q.val=0 :=
    Fin.cases (motive:=fun a=>dot (B.opposedProbes i j ray a) Q.val=0) yR
      (fun a=>Fin.addCases (motive:=fun a=>dot (B.opposedProbes i j ray a.succ) Q.val=0)
        (fun a=>by simpa only [TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using cI a.succ)
        (fun a=>by simpa only [TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using cJ a.succ) a) a
  have Tx (a : Fin (B.k k)) : dot (v (B.A k a.succ)) Q.val=0 := by
    simpa only [joinVectors,Fin.addCases_left] using Q.orthE (Fin.castAdd 1 a)
  have sum0 : finSum (fun a=>(B.l k) a*dot Q.val (v (B.A k a)))=0 := by
    rw [←AwgnFieldProjection.dot_coordinates,B.lz,AwgnFieldProjection.dot_zero_right]
  rw [AwgnFieldProjection.finSum_succ] at sum0
  have T0 : (fun a : Fin (B.k k)=>(B.l k) a.succ*dot Q.val (v (B.A k a.succ)))=(fun _=>0) := by
    funext a
    rw [dot_comm,Tx a,AwgnFieldToolkit.mul_zero]
  rw [T0,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero] at sum0
  have d0 : dot (v (B.A k 0)) Q.val=0 := by
    have b0 := B.lp k 0
    have inv := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show (B.l k) 0≠0 by grind only)
    have eq := congrArg (fun a:R=>a*(1/(B.l k) 0)) sum0
    rw [dot_comm]
    grind only
  have Tk : ∀ a,dot (v (B.A k a)) Q.val=0 := Fin.cases d0 Tx
  have dx : dot (v (B.D d)) Q.val=0 := by
    simpa only [joinVectors,Fin.addCases_right] using Q.orthE (Fin.natAdd (B.k k) (0:Fin 1))
  have eQ := Q.polar (B.D e) (B.dm e) (sep _ (B.da e k) (fun h=>de (B.di h.symm))) (B.dz e)
  exact H.remaining_guard_line_after_spend ki kj rank hb qd yl d e de ort dp Q.val Q.orthW ex Tk dx eQ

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
