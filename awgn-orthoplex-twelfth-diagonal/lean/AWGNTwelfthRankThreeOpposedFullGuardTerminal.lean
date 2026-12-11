import AWGNTwelfthRankThreeOpposedTwoGuardRoutes
import AWGNTwelfthRankThreeOpposedHeadAbsorbsBoth
import AWGNTwelfthRankThreeOpposedRetainedAbsorbsBoth
import AWGNTwelfthTwoGuardAggregateSupport

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem RankThreeOpposedTwoGuardPacket.full_guard_support_finishes {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacket H (fun _=>k)) (oldG : opposedInitialBlendGaugeHistory H) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : B.b=2)
    (qd : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r₀ : R) (r₀p : 0<r₀) (old : (P.cov i).pk.val=(fun a=> -(r₀*(P.cov j).pk.val a))) :
    let D := fun a : Fin 2=>v (B.D (Fin.cast hb.symm a))
    let L : Fin (2+f)→Fin (n+6)→R := Fin.addCases (m:=2) (Fin.cases R0.x (fun _ : Fin 1=>(P.cov k).pk.val)) y
    let w : Fin (2+f)→R := Fin.addCases (m:=2) (Fin.cases R0.Ω (fun _ : Fin 1=>(P.cov k).pk.weight)) (fun _=>1)
    ∀ (c : Fin (2+f)→Fin 2→R) (b : Fin (2+f)),w b=0 → (∀ j,j≠b→0<w j) →
      (∀ a,0<c b a) → (∀ i,L i=(fun j=> -(coordinates D (c i) j))) →
      (∀ j,j≠b→∀ a,0<c b a→dot (D a) (L j)=0) →
      Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  intro D L w c b bz wp cp rep other
  let ρ := fun t=>R0.σ t+H.J
  have rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  let h0 := Fin.castAdd f (0:Fin 2)
  let h1 := Fin.castAdd f (1:Fin 2)
  let F := fun u : Fin f=>Fin.natAdd 2 u
  have diff : h0≠h1 := fun e=>(by decide : (0:Nat)≠1) (congrArg Fin.val e)
  have fh0 u : F u≠h0 := by
    intro e;have eq := congrArg Fin.val e
    change 2+u.val=0 at eq
    omega
  have fh1 u : F u≠h1 := by
    intro e;have eq := congrArg Fin.val e
    change 2+u.val=1 at eq
    omega
  have bz' : b=h0 ∨ b=h1 := by
    revert bz
    refine Fin.addCases (motive:=fun b=>w b=0→b=h0 ∨ b=h1) ?_ ?_ b
    · intro b _
      exact Fin.cases (motive:=fun b=>Fin.castAdd f b=h0 ∨ Fin.castAdd f b=h1)
        (Or.inl rfl) (fun i=>Or.inr (congrArg (Fin.castAdd f) (congrArg Fin.succ (Subsingleton.elim i 0)))) b
    · intro u z
      have z0 : (1:R)=0 := by simpa only [w,Fin.addCases_right] using z
      grind only
  have zero j (ne : j≠b) : L j=(fun _=>0) :=
    orthogonal_negative_guard_span_eq_zero D (c j) (L j) (rep j) (fun a=>other j ne a (cp a))
  have finite (ne : ∀ u,F u≠b) u a : RealConverges (fun t=>Z (ρ t) (B.F u) a) 0 := by
    have J : y u=(fun _=>0) := by simpa only [L,F,Fin.addCases_right] using zero (F u) (ne u)
    rw [←congrFun J a]
    exact limit_along_strict_steps _ _ (yl u a) ρ rs
  let lam := fun d : Fin B.b=>c b (Fin.cast hb d)
  have lp d : 0<lam d := cp _
  have anti : L b=(fun j=> -(coordinates (fun d=>v (B.D d)) lam j)) := by
    rw [rep b]
    exact congrArg (fun U : Fin (n+6)→R=>fun j=> -U j) (full_guard_coefficient_recast hb (fun d=>v (B.D d)) (c b))
  let p := (P.cov k).pk
  rcases bz' with e|e
  · have wz : R0.Ω=0 := by simpa only [e,w,h0,Fin.addCases_left,Fin.cases_zero] using bz
    have pV : p.val=(fun _=>0) := by simpa only [L,p,h1,Fin.addCases_left,show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using zero h1 (fun h=>Ne.symm diff (h.trans e))
    have pW : 0<p.weight := by simpa only [w,p,h1,Fin.addCases_left,show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using wp h1 (fun h=>Ne.symm diff (h.trans e))
    have xeq : R0.x=(fun j=> -(coordinates (fun d=>v (B.D d)) lam j)) := by
      simpa only [e,L,h0,Fin.addCases_left,Fin.cases_zero] using anti
    let pr := p.rebase ρ rs
    have raw a := recovery_limit_when_weight_positive _ _ _ _ pW pr.weightL (pr.valL a)
    have z a : p.val a/p.weight=0 := by rw [congrFun pV a];grind only
    exact R0.head_absorbs_both_guards oldG ki kj rank hb qd K0 sp yl wz lam lp xeq (fun a=>z a ▸ raw a)
      (finite (fun u=>fun h=>fh0 u (h.trans e)))
  · have wz : p.weight=0 := by simpa only [e,w,p,h1,Fin.addCases_left,show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using bz
    have xV : R0.x=(fun _=>0) := by simpa only [L,h0,Fin.addCases_left,Fin.cases_zero] using zero h0 (fun h=>diff (h.trans e))
    have xW : 0<R0.Ω := by simpa only [w,h0,Fin.addCases_left,Fin.cases_zero] using wp h0 (fun h=>diff (h.trans e))
    have peq : p.val=(fun j=> -(coordinates (fun d=>v (B.D d)) lam j)) := by
      simpa only [e,L,p,h1,Fin.addCases_left,show (1:Fin 2)=(0:Fin 1).succ from rfl,Fin.cases_succ] using anti
    have raw a := recovery_limit_when_weight_positive _ _ _ _ xW R0.wL (R0.xL a)
    have z a : R0.x a/R0.Ω=0 := by rw [congrFun xV a];grind only
    exact R0.retained_absorbs_both_guards ki kj rank hb qd K0 sp yl iz jz r₀ r₀p old wz lam lp peq
      (fun a=>z a ▸ raw a) (finite (fun u=>fun h=>fh1 u (h.trans e)))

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
