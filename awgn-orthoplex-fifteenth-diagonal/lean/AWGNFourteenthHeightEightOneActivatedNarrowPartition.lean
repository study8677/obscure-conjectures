import AWGNFourteenthHeightEightOneActivatedReduction
import AWGNFourteenthHeightEightOneActivatedBothSparesPairOrSingle
import AWGNFourteenthHeightEightOneActivatedSecondPartition
import AWGNFourteenthHeightEightOneActivatedSingleSpare

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)
open AwgnBisection (StrictSteps)

def LowSomeGuardsInitialActivationSevenResidual.HeightEightSingleActivationNarrowPending {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 2→Fin B.b) : Prop :=
    (∃ σ : Nat→Nat,∃ _ : StrictSteps σ,∃ O : HistoricalCompactOn H.stage P.W0 ω v σ,
  (B.k j=2 ∧ O.weight=0 ∧ (P.cov j).pk.weight=0 ∧
      ∃ (u : R) (v' : Fin 2→R),0<u ∧ (∀ k,0<v' k) ∧
      (∀ w,O.val w+u*(P.cov j).pk.val w+coordinates (fun k=>v (B.D (l k))) v' w=0) ∧
      CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun k=>v (B.D (l k)))) ∧
      (∀ k,dot (P.cov j).pk.val (y k)=0) ∧ (∀ k u,dot (v (B.D (l k))) (y u)=0))) ∨
    (∃ (k k' : Fin 2),k≠k' ∧ ∃ σ : Nat→Nat,∃ _ : StrictSteps σ,∃ O : HistoricalCompactOn H.stage P.W0 ω v σ,
      let p := (P.cov j).pk
      ((∃ J : Nat,∃ H2 : LowSomeGuardsInitialActivationSevenResidual B i j (Fin.cases (d 0) (fun _ : Fin 1=>l k)) P y,
      ∀ t,H2.stage.σ t=H.stage.σ (σ (t+J))) ∧
      O.weight=0 ∧ (∃ r:R,0<r ∧ (∀ u,O.val u+r*v (B.D (l k)) u=0)) ∧
      dot (v (B.D (l k))) (v (B.D (l k')))=0) ∨
      (p.weight=0 ∧ ∃ c : R,0<c ∧ (∀ u,p.val u+c*v (B.D (l k)) u=0) ∧
        (∀ u,dot (v (B.D (l k))) (y u)=0) ∧ dot (v (B.D (l k))) (v (B.D (l k')))=0) ∨
      (B.k j=2 ∧ O.weight=0 ∧ p.weight=0 ∧
        ∃ (u w : R),0<u ∧ 0<w ∧ (∀ a,O.val a+u*p.val a+w*v (B.D (l k)) a=0) ∧
        CoordinateIndependent (Fin.cases p.val (fun _ : Fin 1=>v (B.D (l k)))) ∧
        dot p.val (v (B.D (l k')))=0 ∧ (∀ f,dot p.val (y f)=0) ∧
        (∀ f,dot (v (B.D (l k))) (y f)=0) ∧ dot (v (B.D (l k))) (v (B.D (l k')))=0))

set_option maxHeartbeats 19000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.height_eight_one_activated_second_narrow_pending {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 2→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j=3) (ij : i≠j) (iz : (P.cov i).pk.weight=0)
    (r : Fin 1→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨
    OneMacroTerminalSevenResidual base Z B.F (f+1) ∨
    H.HeightEightSingleActivationNarrowPending l := by
  rcases H.height_eight_one_activated_second_pending l li dl cross rank ij iz r rp relA K0 sp yl with done|two|one|res
  · exact Or.inl done
  · exact Or.inr (Or.inl two)
  · exact Or.inr (Or.inr (Or.inl one))
  rcases res with tri|⟨σ,ss,O,a,I,c,_lo,_hi,Ii,Iz,cp,cz,bas,ort,k,hit,no⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl tri)))
  let k' : Fin 2 := if k=0 then 1 else 0
  have kk : k≠k' := by
    have all : ∀ j : Fin 2,j=0 ∨ j=1 := by decide
    rcases all k with e|e <;> dsimp [k'] <;> rw [e] <;> decide
  rcases H.height_eight_second_single_spare_support_with_sponsor l li dl cross rank σ ss O K0 sp yl I Ii c cp k k' kk Iz cz bas ort hit no with
    done|rest
  · exact Or.inr (Or.inr (Or.inl done))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k,k',kk,σ,ss,O,rest⟩)))

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
