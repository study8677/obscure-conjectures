import AWGNFourteenthHistoryThreeCoversRankSixLineFullClosure
import AWGNFourteenthMixedPairHistoricalCross
import AWGNPreparedGuardSponsorRay
import AWGNFourteenthRankFivePurePairGuardLine
import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthOneGuardHistoryGuardOpposed
import AWGNFourteenthHistoryCoversFullSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_mixed_then_head_guard_three_covers_line_closes {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j₀ j k l : Fin B.q) (ji : j≠i) (ki : k≠i) (li : l≠i) (jk : j≠k) (jl : j≠l) (kl : k≠l)
    (g d : Fin B.b) (dg₀ : d≠g)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : B.k i+((B.k j+B.k k)+B.k l)=4)
    (H : LowOneGuardInitialActivationSevenResidual B i j₀ g P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (xz : X.weight=0) (u : R) (up : 0<u) (opp : ∀ a,X.val a+u*v (B.D d) a=0)
    (iz : (P.cov i).pk.weight=0) (r : R) (rp : 0<r)
    (first : ∀ a,(P.cov i).pk.val a+r*v (B.D g) a=0)
    (gg : dot (v (B.D g)) (v (B.D d))=0)
    (gp : ∀ z,z=j∨z=k∨z=l→dot (v (B.D d)) (P.cov z).pk.val=0)
    (gy : ∀ a,dot (v (B.D d)) (y a)=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) := by
  classical
  have nz z : z=j∨z=k∨z=l→z≠i := by
    rintro (rfl|rfl|rfl)
    · exact ji
    · exact ki
    · exact li
  let stage z (zi : z≠i) := Classical.choice (B.low_one_guard_initial_activation i z (Ne.symm zi) g P iz r rp first K0 sp y yl)
  let A := B.activatesOneSites i g
  let E := B.activatesOneProbes i g
  have da b : B.D d≠A b := Fin.addCases (motive:=fun b=>B.D d≠A b)
    (fun b=>by simpa only [A,activatesOneSites,Fin.addCases_left] using B.da d i b)
    (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using fun h=>dg₀ (B.di h)) b
  have eg a : dot (E a) (v (B.D d))=0 := Fin.addCases (motive:=fun a=>dot (E a) (v (B.D d))=0)
    (fun a=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
    (fun _=>by simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_right] using gg) a
  let Lc := H.stage
  let D := B.D d
  have mem := H.mem
  have inj := H.inj
  have di : CoordinateIndependent (fun _ : Fin 1=>v D) :=
    independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd (fun _=>d) (fun _ _ _=>Subsingleton.elim _ _)
  have dp : 0<dot (v D) (v D) := by
    have non := AwgnFieldProjection.dot_self_nonneg (v D)
    apply Classical.byContradiction
    intro no
    have zz := AwgnFieldProjection.dot_self_eq_zero (v D) (by grind only)
    have e := di (fun _=>1) (fun a=>by
      change AwgnFieldProjection.finSum (fun _ : Fin 1=>(1:R)*v D a)=0
      simp only [zz a,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]) 0
    grind only
  have cancel : X.val=(fun a=> -(u*v D a)) :=
    funext fun a=>awgn_add_eq_zero_negative _ _ (opp a)
  obtain ⟨J,act,time⟩ := X.activateRemainingGuardOnSampledBaseSeven ss P.WL K0 sp mem inj
    H.pInd H.pW D (B.dm d) da (B.dz d) dp eg u up xz cancel P.iw P.iv
  let τ := fun t=>Lc.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences Lc.σ σ Lc.ss ss
  let L' := act.unbaseSixResidual (fr:=P.frame) τ ts
  let E' := joinVectors E (fun _ : Fin 1=>v D)
  let A' := appendReservedOwner A D
  have m' a : A' a∈base := Fin.addCases (motive:=fun a=>A' a∈base)
    (fun a=>by simpa only [A',append_reserved_owner_left] using mem a)
    (fun _=>by simpa only [A',append_reserved_owner_right] using B.dm d) a
  have i' : Function.Injective A' := append_reserved_owner_injective A D inj (fun a=>Ne.symm (da a))
  have sep U (old : ∀ a,U≠A a) (ud : U≠D) b : U≠A' b :=
    Fin.addCases (motive:=fun b=>U≠A' b)
      (fun b=>by simpa only [A',append_reserved_owner_left] using old b)
      (fun _=>by simpa only [A',append_reserved_owner_right] using ud) b
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have WD a : dot (P.W0 a) (v D)=0 := geom.2.1 _ (B.dm d) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm d)) a
  have mix (y : Fin (n+7)→R) (e : ∀ a,dot (E a) y=0) (g : dot (v D) y=0) a : dot (E' a) y=0 :=
    Fin.addCases (motive:=fun a=>dot (E' a) y=0)
      (fun a=>by simpa only [E',joinVectors,Fin.addCases_left] using e a)
      (fun _=>by simpa only [E',joinVectors,Fin.addCases_right] using g) a
  have wi := AwgnFieldProjection.independent_orthogonal_join E (fun _ : Fin 1=>v D) H.pInd di (fun a _=>eg a)
  have ww a b : dot (P.W0 a) (E' b)=0 := (dot_comm _ _).trans
    (mix _ (fun b=>(dot_comm _ _).trans (H.pW a b)) ((dot_comm _ _).trans (WD a)) b)
  have cross (p q : Fin B.q) (hp : p=j∨p=k∨p=l) (hq : q=j∨q=k∨q=l)
      (δ : Nat→Nat) (ds : StrictSteps δ)
      (R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.opposedSites p q) (B.opposedProbes p q (P.cov q).pk.val))
      (Y : HistoricalCompactOn R' P.W0 ω v δ) (φ : Nat→Nat) (fs : StrictSteps φ)
      (clk : ∀ t,R'.σ (δ t)=L'.σ (φ t)) a : dot (E' a) Y.val=0 := by
    let M := B.opposedSites p q
    have apart U (uk : ∀ a,U≠B.A p a) (ul : ∀ a,U≠B.A q a) b : U≠M b :=
      Fin.addCases (motive:=fun b=>U≠M b)
        (fun a=>by simpa only [M,opposedSites,Fin.addCases_left] using uk a)
        (fun a=>by simpa only [M,opposedSites,Fin.addCases_right] using ul a) b
    have pa z (zk : z≠p) (zl : z≠q) a b : B.A z a≠M b :=
      apart _ (B.dis z p zk a) (B.dis z q zl a) b
    have old a b : A a≠M b := Fin.addCases (motive:=fun a=>A a≠M b)
      (fun a=>by simpa only [A,activatesOneSites,Fin.addCases_left] using pa i (Ne.symm (nz p hp)) (Ne.symm (nz q hq)) a b)
      (fun _=>by simpa only [A,activatesOneSites,Fin.addCases_right] using apart _ (B.da g p) (B.da g q) b) a
    have ye := B.mixed_pair_historical_cross P i g iz r rp first R' δ ds Y
      (pa i (Ne.symm (nz p hp)) (Ne.symm (nz q hq))) (apart _ (B.da g p) (B.da g q)) sp
    let ξ := fun t=>φ t+J
    have xs : StrictSteps ξ := fun t=>Nat.add_lt_add_right (fs t) J
    have clock : (fun t=>τ (ξ t))=(fun t=>R'.σ (δ t)) := by
      funext t
      have e := clk t
      change R'.σ (δ t)=τ (act.σ (φ t)) at e
      rw [time] at e
      exact e.symm
    let raw := fun t=>coordinates (fun a=>Z (τ t) (A a)) (Lc.θ (σ t))
    let val := fun t=>orthogonalResidual (fun j=>P.W (τ t) (X.block.p j)) (X.block.hp t) (raw t)
    let wt := fun t=>compactSiteWeight (fun _ : Fin 1=>val t) 0
    let S0 := HistoricalGuardSponsor.ofPreparedRay X.block mem (fun t u=>le_of_lt (Lc.tp (σ t) u))
      (fun t=>Lc.tm (σ t)) wt (fun _=>le_of_lt (compact_weight_positive _ _)) (xz ▸ X.limW)
      (v D) u up X.val cancel X.limV
    let Packet (seq : Nat→Nat) := ∃ S : HistoricalGuardSponsor (fun t=>P.W (seq t)) (fun t=>Z (seq t))
      P.o (fun D=>D∈base) (fun t=>s (seq t)) K P.S (v D),∀ a b,S.atoms a≠M b
    have old0 : Packet (fun t=>τ (ξ t)) := ⟨S0.along ξ xs,old⟩
    obtain ⟨S',sdis⟩ : Packet (fun t=>R'.σ (δ t)) := clock ▸ old0
    have yg := Y.noReturnFromSponsor sp (v D) S' sdis
      (Y.polar _ (B.dm d) (apart _ (B.da d p) (B.da d q)) (B.dz d))
    exact mix Y.val ye yg a
  rcases B.history_three_covers_rank_six_line_full_closure j k l jk jl kl P K0 sp y yl (by omega)
    L' m' i' (fun a=>sep _ (H.fdis a) (Ne.symm (B.df d a)))
    (fun z hz u=>sep _ ((stage z (nz z hz)).jdis u) (Ne.symm (B.da d z u)))
    wi ww (fun a b=>mix _ (H.pY · b) (gy b) a)
    (fun z hz=>mix _ (stage z (nz z hz)).pJ (gp z hz))
    (fun z hz a b=>mix _ (fun a=>(stage z (nz z hz)).pTail a b) ((dot_comm _ _).trans (B.ed z b d)) a)
    cross with win|win
  · exact Or.inr win
  · exact Or.inl win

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
