import AWGNFourteenthOneGuardCoverGuardUntilMixed
import AWGNAlignedHistoryCoverOpposedRetainingHistorySeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.two_guard_histories_cover_opposed {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k : Fin B.q) (d l : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let A := B.activatesOneSites i d
    let M := B.activatesOneSites j l
    let E := B.activatesOneProbes i d
    let D := B.activatesOneProbes j l
    let T := fun a : Fin (B.k k)=>v (B.A k a.succ)
    ∀ (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
      (R0 : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M D)
      (time : ∀ t,R0.σ t=L.σ t)
      (σ : Nat→Nat) (_ss : StrictSteps σ) (PA : HistoricalCompactOn L P.W0 ω v σ)
      (PB : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) P.W0 ω v σ),
    (∀ a,A a∈base) → (∀ a,M a∈base) → Function.Injective A → Function.Injective M →
    (∀ a b,M a≠A b) → (∀ a b,B.A k a≠A b) → (∀ a b,B.A k a≠M b) →
    (∀ a b,B.F a≠A b) → (∀ a b,B.F a≠M b) →
    (P.cov j).pk.weight=0 → ∀ u : R,0<u → (P.cov j).pk.val=(fun a=> -(u*v (B.D l) a)) →
    PA.weight=0 → (P.cov k).pk.weight=0 → ∀ r : R,0<r →
    PA.val=(fun a=> -(r*(P.cov k).pk.val a)) →
    (B.k i+1+B.k k)+(B.k j+1)=5 →
    CoordinateIndependent E → CoordinateIndependent D →
    (∀ a b,dot (E a) (D b)=0) → (∀ a b,dot (E a) (T b)=0) → (∀ a b,dot (D a) (T b)=0) →
    (∀ a b,dot (P.W0 a) (E b)=0) → (∀ a b,dot (P.W0 a) (D b)=0) →
    (∀ a,dot (E a) (P.cov k).pk.val=0) → (∀ a,dot (D a) (P.cov k).pk.val=0) →
    (∀ a,dot (E a) PB.val=0) → dot (P.cov k).pk.val PB.val=0 →
    (∀ a b,dot (E a) (y b)=0) → (∀ a b,dot (D a) (y b)=0) → (∀ a,dot (P.cov k).pk.val (y a)=0) →
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  intro A M E D T L R0 time σ ss PA PB ag mg ai mi ma ka km fa fm jz u up jbal
    az kz r rp opp dim ei di ed et dt ew dw ep dp ex px ey dy py
  let τ := fun t=>L.σ (σ t)
  have ts := strict_steps_compose_sequences L.σ σ L.ss ss
  let ps := P.rebase τ ts
  have spp t : 0<s (τ t) := sp (τ t)
  obtain ⟨rates⟩ := (ps.cov k).centered ps.WL ps.frame (B.am k) kz (B.lp k) (B.lm k) (B.lz k)
    (fun a b=>ps.iv _ (B.am k a) b)
  let U := joinVectors E T
  have ui : CoordinateIndependent U := AwgnFieldProjection.independent_orthogonal_join _ _ ei (B.tail_independent k) et
  have tw a b : dot (P.W0 a) (T b)=0 := (physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    s K P.H P.Q P.S P.G P.frame).2.1 _ (B.am k b.succ) _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am k b.succ)) a
  have geo := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k k)=>⟨k,a.succ⟩) id strictStepsIdentity (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have tp a : dot (T a) (P.cov k).pk.val=0 := by
    simpa only [T,Fin.addCases_left] using geo.2.1 a (Fin.castAdd f k)
  have ty a b : dot (T a) (y b)=0 := by
    simpa only [T,Fin.addCases_right] using geo.2.1 a (Fin.natAdd B.q b)
  have tx a : dot (T a) PB.val=0 :=
    PB.orthogonalPositiveCore (B.A k) (B.am k) (B.az k) km (B.l k) (B.lp k) (B.lz k) a.succ
  have row (x : Fin (n+7)→R) (l : ∀ a,dot (E a) x=0) (r : ∀ a,dot (T a) x=0) a :
      dot (U a) x=0 := Fin.addCases (motive:=fun a=>dot (U a) x=0)
    (fun a=>by simpa only [U,joinVectors,Fin.addCases_left] using l a)
    (fun a=>by simpa only [U,joinVectors,Fin.addCases_right] using r a) a
  refine aligned_history_cover_opposed_retaining_history_seven L R0 time σ ss PA PB (P.cov k).pk
    Fin.succ (fun _=>rfl) ag mg (B.am k) ai mi (B.ai k) ma (fun a b=>Ne.symm (ka b a))
    (fun a b=>Ne.symm (km b a)) 0 0 0 B.F B.fm B.fi fa fm (fun a b=>B.fa a k b) y yl
    K0 sp P.WL P.iw P.iv r rp az kz opp dim ui di
    (fun a b=>(dot_comm _ _).trans (row _ (fun c=>(dot_comm _ _).trans (ew a c))
      (fun c=>(dot_comm _ _).trans (tw a c)) b)) dw (row _ ep tp) dp
    (fun a b=>row _ (fun c=>ed c b) (fun c=>(dot_comm _ _).trans (dt b c)) a)
    (row _ ex tx) px (fun a b=>row _ (fun c=>ey c b) (fun c=>ty c b) a) dy py rates ?_
  intro ar e' A' E' stage δ ds Y mA
  have qs : StrictSteps (fun t=>stage.σ (δ t)) := strict_steps_compose_sequences _ _ stage.ss ds
  let η := fun t=>stage.σ (δ t)
  have dis a b : B.A j a≠A' b := fun e=>mA (Fin.castAdd 1 a) b (by
    simpa only [M,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using e)
  have ds' b : B.D l≠A' b := fun e=>mA (Fin.natAdd (B.k j+1) (0:Fin 1)) b (by
    simpa only [M,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using e)
  let sponsor := HistoricalGuardSponsor.ofCover (ps.cov j).pk (B.am j) spp (v (B.D l)) u up jz jbal
  have p := Y.noReturnFromSponsor spp (v (B.D l)) (sponsor.along η qs) dis (Y.polar _ (B.dm l) ds' (B.dz l))
  have t := Y.orthogonalPositiveCore (B.A j) (B.am j) (B.az j) dis (B.l j) (B.lp j) (B.lz j)
  intro a
  exact Fin.addCases (motive:=fun a=>dot (D a) Y.val=0)
    (fun a=>by simpa only [D,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using t a.succ)
    (fun _=>by simpa only [D,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using p) a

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
