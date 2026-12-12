import AWGNFourteenthRepeatedOneGuardReindexed
import AWGNFourteenthSomeGuardsRepeatedScheduled

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 11000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.head_absorbs_two_after_family_scheduled {m n f h zc : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin zc→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin 2→Fin B.b) (li : Function.Injective l)
    (dl : ∀ k u,d k≠l u) (cross : ∀ k u,dot (v (B.D (d k))) (v (B.D (l u)))=0)
    (σ : Nat→Nat) (ss : StrictSteps σ) (O : HistoricalCompactOn H.stage P.W0 ω v σ)
    (oz : O.weight=0) (c : Fin 2→R) (cp : ∀ k,0<c k) (anti : O.val=(fun j=> -(coordinates (fun k=>v (B.D (l k))) c j)))
    (eY : ∀ k f,dot (v (B.D (l k))) (y f)=0) (eJ : ∀ k,dot (v (B.D (l k))) (P.cov j).pk.val=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) :
    ∃ J : Nat,∃ H2 : LowSomeGuardsInitialActivationSevenResidual B i j (Fin.addCases (motive:=fun _=>Fin B.b) d l) P y,
      ∀ t,H2.stage.σ t=H.stage.σ (σ (t+J)) := by
  let Q : Fin (zc+2)→Fin B.b := Fin.addCases d l
  obtain ⟨J0,stage,e0,mem,inj,fd,jd,ind,W,Y,J,E,ds,po⟩ := H.head_absorbs_some_spares_with_history_schedule l
    li dl cross σ ss O oz c cp anti eY eJ K0 sp
  have join3 {α : Type} {a : Nat} (x : Fin a→α) (w : Fin B.b→α) :
      Fin.addCases (motive:=fun _=>α) (Fin.addCases (motive:=fun _=>α) x (fun k=>w (d k))) (fun k=>w (l k))=
        Fin.addCases (motive:=fun _=>α) x (fun k=>w (Q k)) := by
    funext t
    refine Fin.addCases (motive:=fun t=>Fin.addCases (motive:=fun _=>α)
      (Fin.addCases (motive:=fun _=>α) x (fun k=>w (d k))) (fun k=>w (l k)) t=
      Fin.addCases (motive:=fun _=>α) x (fun k=>w (Q k)) t) ?_ ?_ t
    · intro t
      refine Fin.addCases (motive:=fun t=>Fin.addCases (motive:=fun _=>α)
        (Fin.addCases (motive:=fun _=>α) x (fun k=>w (d k))) (fun k=>w (l k)) (Fin.castAdd 2 t)=
        Fin.addCases (motive:=fun _=>α) x (fun k=>w (Q k)) (Fin.castAdd 2 t)) ?_ ?_ t
      · intro t
        rw [Fin.addCases_left,Fin.addCases_left,show Fin.castAdd 2 (Fin.castAdd zc t)=Fin.castAdd (zc+2) t from Fin.ext rfl,
          Fin.addCases_left]
      · intro t
        rw [Fin.addCases_left,Fin.addCases_right,show Fin.castAdd 2 (Fin.natAdd a t)=Fin.natAdd a (Fin.castAdd 2 t) from Fin.ext rfl,
          Fin.addCases_right]
        simp only [Q,Fin.addCases_left]
    · intro t
      rw [Fin.addCases_right,show Fin.natAdd (a+zc) t=Fin.natAdd a (Fin.natAdd zc t) from Fin.ext (by simp;omega),
        Fin.addCases_right]
      simp only [Q,Fin.addCases_right]
  have eqM : Fin.addCases (motive:=fun _=>CentroidBlock m) (B.activatesSomeSites i d) (fun k=>B.D (l k))=B.activatesSomeSites i Q :=
    join3 (B.A i) B.D
  have eqT : joinVectors (B.activatesSomeProbes i d) (fun k=>v (B.D (l k)))=B.activatesSomeProbes i Q :=
    join3 (fun k : Fin (B.k i)=>v (B.A i k.succ)) (fun u=>v (B.D u))
  let stage' := eqT ▸ eqM ▸ stage
  have st : ∀ t,stage'.σ t=H.stage.σ (σ (t+J0)) := by
    intro t
    dsimp only [stage']
    have castσ {A0 A1 : Fin ((B.k i+1)+(zc+2))→CentroidBlock m}
        {E0 E1 : Fin (B.k i+(zc+2))→Fin (n+7)→R}
        (a : A0=A1) (b : E0=E1)
        (S0 : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A0 E0) :
        (show ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A1 E1 from b ▸ a ▸ S0).σ t=S0.σ t := by
      cases a
      cases b
      rfl
    exact (castσ eqM eqT stage).trans (e0 t)
  refine ⟨J0,⟨stage',eqM ▸ inj,eqM ▸ mem,eqM ▸ fd,eqM ▸ jd,eqT ▸ ind,eqT ▸ W,eqT ▸ Y,eqT ▸ J,eqT ▸ E,?_,?_⟩,st⟩
  · intro k no a
    have dk u : d u≠k := fun he=>no (Fin.castAdd 2 u) (by simpa only [Q,Fin.addCases_left] using he)
    have lk u : l u≠k := fun he=>no (Fin.natAdd zc u) (by simpa only [Q,Fin.addCases_right] using he)
    have h := ds k dk lk a
    rwa [←eqM]
  · intro k no a cross'
    have dk u : d u≠k := fun he=>no (Fin.castAdd 2 u) (by simpa only [Q,Fin.addCases_left] using he)
    have od u : dot (v (B.D (d u))) (v (B.D k))=0 := by simpa only [Q,Fin.addCases_left] using cross' (Fin.castAdd 2 u)
    have ol u : dot (v (B.D (l u))) (v (B.D k))=0 := by simpa only [Q,Fin.addCases_right] using cross' (Fin.natAdd zc u)
    have h := po k dk od ol a
    rwa [←eqT]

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
