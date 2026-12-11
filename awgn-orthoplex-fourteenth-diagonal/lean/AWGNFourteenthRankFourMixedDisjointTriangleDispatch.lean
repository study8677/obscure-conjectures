import AWGNFourteenthRankFourMixedThenPureTriangle
import AWGNFourteenthFourTailRankExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_mixed_disjoint_triangle_dispatch {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j : Fin B.q) (d : Fin B.b) (hq : B.q=4) (ha : B.a=4) (count : base.length=h+f)
    (I : Fin 3→Fin B.q) (Ii : Function.Injective I) (ni : ∀ a,I a≠i)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (opp : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0)
    (J : Fin 3→Fin 4) (Ji : Function.Injective J) (no : ∀ a,J a≠0)
    (c : Fin 3→R) (cp : ∀ a,0<c a) :
    let p := (Fin.cases X.val (fun k=>(P.cov (I k)).pk.val) : Fin 4→Fin (n+7)→R)
    let g := (Fin.cases X.weight (fun k=>(P.cov (I k)).pk.weight) : Fin 4→R)
    (∀ a,g (J a)=0) → coordinates (fun a=>p (J a)) c=(fun _=>0) →
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  intro p g wz bal
  classical
  have suc a : ∃ b : Fin 3,J a=b.succ :=
    Fin.cases (motive:=fun b=>b≠0→∃ k : Fin 3,b=k.succ)
      (fun h=>False.elim (h rfl)) (fun b _=>⟨b,rfl⟩) (J a) (no a)
  let k a := Classical.choose (suc a)
  have ke a : J a=(k a).succ := Classical.choose_spec (suc a)
  let Kc a := I (k a)
  have ki : Function.Injective Kc := fun _ _ eq=>Ji ((ke _).trans ((congrArg Fin.succ (Ii eq)).trans (ke _).symm))
  have pi a : p (J a)=(P.cov (Kc a)).pk.val := by rw [ke];rfl
  have z a : (P.cov (Kc a)).pk.weight=0 := by simpa only [ke,g,Fin.cases_succ,Kc] using wz a
  have dep : coordinates (fun a=>(P.cov (Kc a)).pk.val) c=(fun _=>0) := (funext pi) ▸ bal
  have rk := (B.four_tail_rank_exact hq count i (Kc 0) (Kc 1) (Kc 2)
    (Ne.symm (ni _)) (Ne.symm (ni _)) (Ne.symm (ni _))
    (fun h=>(by decide : (0:Fin 3)≠1) (ki h)) (fun h=>(by decide : (0:Fin 3)≠2) (ki h))
    (fun h=>(by decide : (1:Fin 3)≠2) (ki h))).trans ha
  exact B.rank_four_mixed_then_pure_triangle i j d Kc ki (fun a=>ni (k a)) (by omega)
    P K0 sp y yl H σ ss X iz u up opp z c cp dep

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
