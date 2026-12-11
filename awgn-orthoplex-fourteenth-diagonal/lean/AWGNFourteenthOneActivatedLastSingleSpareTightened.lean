import AWGNFourteenthRetainedProperSubsetLastSpareComplete
import AWGNFourteenthOneActivatedSecondOnlyOneSpare
import AWGNFourteenthSecondSingleSpareSupportWithSponsor

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 17000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.one_activated_last_single_spare_only_repeated_pending {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin 1→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 2→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (rank : B.k i+B.k j=2) (ij : i≠j) (iz : (P.cov i).pk.weight=0)
    (r : Fin 1→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F f) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F f) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F f) ∨
    OneMacroTerminalSevenResidual base Z B.F f ∨
    ∃ k k' : Fin 2,k≠k' ∧ dot (v (B.D (l k))) (v (B.D (l k')))=0 ∧
      (∃ (σ : Nat→Nat) (_ : StrictSteps σ) (O : HistoricalCompactOn H.stage P.W0 ω v σ),
        (∃ J : Nat,∃ H2 : LowSomeGuardsInitialActivationSevenResidual B i j (Fin.cases (d 0) (fun _ : Fin 1=>l k)) P y,
          ∀ t,H2.stage.σ t=H.stage.σ (σ (t+J))) ∧
        O.weight=0 ∧ ∃ r:R,0<r ∧ (∀ u,O.val u+r*v (B.D (l k)) u=0)) := by
  classical
  rcases H.one_activated_second_only_one_spare_pending l li dl cross rank ij iz r rp relA K0 sp yl with
    done|two|one|⟨σ,ss,O,a,I,c,lo,hi,Ii,Iz,cp,cz,bas,ort,k,hit,no⟩
  · exact Or.inl done
  · exact Or.inr (Or.inr (Or.inl two))
  · exact Or.inr (Or.inr (Or.inr (Or.inl one)))
  let k' : Fin 2 := if k=0 then 1 else 0
  have kk : k≠k' := by
    have all : ∀ j : Fin 2,j=0 ∨ j=1 := by decide
    rcases all k with e|e <;> dsimp [k'] <;> rw [e] <;> decide
  have ortG : dot (v (B.D (l k))) (v (B.D (l k')))=0 := by
    obtain ⟨i,hi⟩ := hit
    have h := ort (Fin.natAdd 2 (Fin.castAdd f k')) no i
    rw [hi] at h
    simpa only [Fin.addCases_right,Fin.addCases_left] using h
  rcases H.second_single_spare_support_with_sponsor l li dl cross rank σ ss O K0 sp yl I Ii c cp k k' kk
    Iz cz bas ort hit no with done|⟨repeated,oz,rr,rrp,rrL⟩|⟨z,u,up,rel,oy,_⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl done)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k,k',kk,ortG,σ,ss,O,repeated,oz,rr,rrp,rrL⟩)))
  · let g : Fin 1→Fin B.b := fun _=>l k
    let w : Fin 1→R := fun _=>u
    have rel' : (P.cov j).pk.val=(fun a=> -(coordinates (fun b=>v (B.D (g b))) w a)) := by
      funext a
      have he := rel a
      simp only [g,w,coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
      grind only
    have relA' : (P.cov i).pk.val=(fun a=> -(r 0*v (B.D (d 0)) a)) := by
      rw [relA];funext a
      simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    have gA (b : Fin 1) : dot (v (B.D (g b))) (P.cov i).pk.val=0 := by
      have c := (dot_comm _ _).trans (cross 0 k)
      change dot (v (B.D (l k))) (v (B.D (d 0)))=0 at c
      rw [relA']
      have H : (fun a=> -(r 0*v (B.D (d 0)) a))=(fun a=> (-r 0)*v (B.D (d 0)) a) := by funext a;grind only
      rw [H,dot_scale_right_real]
      change (-r 0)*dot (v (B.D (l k))) (v (B.D (d 0)))=0
      rw [c,AwgnFieldToolkit.mul_zero]
    rcases H.retained_absorbs_proper_subset_last_spare_complete_six g (fun _ _ _=>Subsingleton.elim _ _) ij
      (fun a _=>dl a k) (fun a _=>cross a k) (by omega) iz z r rp relA w (fun _=>up) rel' gA
      (fun _=>oy) (l k') (fun a=>dl a k') (fun _ e=>kk (li e)) (fun a=>cross a k') (fun _=>ortG) K0 sp yl
      with three|two|one
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl two))
    · exact Or.inr (Or.inr (Or.inr (Or.inl one)))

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
