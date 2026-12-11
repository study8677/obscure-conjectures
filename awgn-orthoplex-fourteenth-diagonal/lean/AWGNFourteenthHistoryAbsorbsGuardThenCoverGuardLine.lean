import AWGNSampledHistorySponsorExactClock
import AWGNFourteenthHistoryOneCoverGuardLineClosesWithLineage
import AWGNPreparedGuardSponsorRay
import AWGNFourteenthRankThreeTwoCoversOneGuardThenTriangle

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_absorbs_guard_then_cover_guard_line {m n f h a e : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (k i : Fin B.q) (ki : k≠i) (d g : Fin B.b) (gd : g≠d)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : (e+1)+B.k k=6)
    {Ac : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (Lc : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame Ac E)
    (mem : ∀ a,Ac a∈base) (inj : Function.Injective Ac)
    (fd : ∀ u a,B.F u≠Ac a) (kd : ∀ u a,B.A k u≠Ac a)
    (da : ∀ a,B.D d≠Ac a) (ga : ∀ a,B.D g≠Ac a)
    (EI : CoordinateIndependent E) (EW : ∀ a b,dot (P.W0 a) (E b)=0)
    (ey : ∀ a b,dot (E a) (y b)=0)
    (eRaw : ∀ a b,dot (E a) (v (B.A k b))=0)
    (ek : ∀ a,dot (E a) (P.cov k).pk.val=0)
    (egd : ∀ a,dot (E a) (v (B.D d))=0) (egg : ∀ a,dot (E a) (v (B.D g))=0)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn Lc P.W0 ω v σ)
    (xz : X.weight=0) (u : R) (up : 0<u) (opp : ∀ a,X.val a+u*v (B.D d) a=0)
    (gk : dot (v (B.D d)) (P.cov k).pk.val=0)
    (gg : dot (v (B.D d)) (v (B.D g))=0)
    (gy : ∀ a,dot (v (B.D d)) (y a)=0)
    (oldCross : ∀ (R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.activatesOneSites k g) (B.activatesOneProbes k g)),
      ∀ (δ : Nat→Nat),StrictSteps δ → ∀ Y : HistoricalCompactOn R' P.W0 ω v δ,
      ∀ χ : Nat→Nat,StrictSteps χ→(∀ t,Lc.σ (σ (χ t))=R'.σ (δ t))→∀ a,dot (E a) Y.val=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  let D := B.D d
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
    EI EW D (B.dm d) da (B.dz d) dp egd u up xz cancel P.iw P.iv
  let τ := fun t=>Lc.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences Lc.σ σ Lc.ss ss
  let L' := act.unbaseSixResidual (fr:=P.frame) τ ts
  let E' := joinVectors E (fun _ : Fin 1=>v D)
  let A' := appendReservedOwner Ac D
  have m' a : A' a∈base := Fin.addCases (motive:=fun a=>A' a∈base)
    (fun a=>by simpa only [A',append_reserved_owner_left] using mem a)
    (fun _=>by simpa only [A',append_reserved_owner_right] using B.dm d) a
  have i' : Function.Injective A' := append_reserved_owner_injective Ac D inj (fun a=>Ne.symm (da a))
  have sep U (old : ∀ a,U≠Ac a) (ud : U≠D) b : U≠A' b :=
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
  have wi := AwgnFieldProjection.independent_orthogonal_join E (fun _ : Fin 1=>v D) EI di (fun a _=>egd a)
  have ww a b : dot (P.W0 a) (E' b)=0 := (dot_comm _ _).trans
    (mix _ (fun b=>(dot_comm _ _).trans (EW a b)) ((dot_comm _ _).trans (WD a)) b)
  have cross (R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.activatesOneSites k g) (B.activatesOneProbes k g))
      (δ : Nat→Nat) (ds : StrictSteps δ)
      (Y : HistoricalCompactOn R' P.W0 ω v δ) (φ : Nat→Nat) (fs : StrictSteps φ)
      (clk : ∀ t,R'.σ (δ t)=L'.σ (φ t)) a : dot (E' a) Y.val=0 := by
    let M := B.activatesOneSites k g
    have apart U (uk : ∀ a,U≠B.A k a) (ug : U≠B.D g) b : U≠M b :=
      Fin.addCases (motive:=fun b=>U≠M b)
        (fun a=>by simpa only [M,activatesOneSites,Fin.addCases_left] using uk a)
        (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using ug) b
    have old a b : Ac a≠M b :=
      Ne.symm (Fin.addCases (motive:=fun b=>M b≠Ac a)
        (fun b=>by simpa only [M,activatesOneSites,Fin.addCases_left] using kd b a)
        (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using ga a) b)
    let ξ := fun t=>φ t+J
    have xs : StrictSteps ξ := fun t=>Nat.add_lt_add_right (fs t) J
    have clock t : Lc.σ (σ (ξ t))=R'.σ (δ t) := by
      have e := clk t
      change R'.σ (δ t)=τ (act.σ (φ t)) at e
      rw [time] at e
      exact e.symm
    have gy := Y.noReturnFromHistoryOnExactClock X sp mem old ξ xs clock (v D) u up xz cancel
      (Y.polar _ (B.dm d) (apart _ (B.da d k) (fun e=>gd (B.di e.symm))) (B.dz d))
    exact mix Y.val (oldCross R' δ ds Y ξ xs clock) gy a
  exact B.history_one_cover_guard_line_closes_with_lineage k i ki g P K0 sp y yl rank
    L' m' i' (fun a=>sep _ (fd a) (Ne.symm (B.df d a)))
    (fun a=>sep _ (kd a) (Ne.symm (B.da d k a)))
    (sep _ ga (fun h=>gd (B.di h)))
    wi ww (fun a b=>mix _ (ey · b) (gy b) a)
    (fun a b=>mix _ (fun a=>eRaw a b) ((dot_comm _ _).trans (B.ed k b d)) a)
    (mix _ ek gk) (mix _ egg gg) cross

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
