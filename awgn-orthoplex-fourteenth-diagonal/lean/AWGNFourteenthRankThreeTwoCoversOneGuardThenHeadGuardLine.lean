import AWGNFourteenthHistoryOneCoverGuardLineClosesWithLineage
import AWGNPreparedGuardSponsorRay
import AWGNFourteenthRankThreeTwoCoversOneGuardThenTriangle

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_two_covers_one_guard_then_head_guard_line {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k : Fin B.q) (ij : i≠j) (ki : k≠i) (kj : k≠j) (d₀ d g : Fin B.b) (gd : g≠d) (d0 : d₀≠d) (g0 : d₀≠g)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : (B.k i+B.k j)+B.k k=3)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d₀)))
    (ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d₀))))
    (qy : ∀ a,dot (P.cov j).pk.val (y a)=0) (dy : ∀ a,dot (v (B.D d₀)) (y a)=0)
    (qk : dot (P.cov j).pk.val (P.cov k).pk.val=0) (dk : dot (v (B.D d₀)) (P.cov k).pk.val=0)
    (qd : dot (P.cov j).pk.val (v (B.D d))=0) (dd : dot (v (B.D d₀)) (v (B.D d))=0)
    (qg : dot (P.cov j).pk.val (v (B.D g))=0) (dg : dot (v (B.D d₀)) (v (B.D g))=0)
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (entryJoin3 (B.A i) (B.A j) (fun _ : Fin 1=>B.D d₀)) (B.guardTriangleNormals P i j d₀))
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (xz : X.weight=0) (u : R) (up : 0<u) (opp : ∀ a,X.val a+u*v (B.D d) a=0)
    (gk : dot (v (B.D d)) (P.cov k).pk.val=0)
    (gg : dot (v (B.D d)) (v (B.D g))=0)
    (gy : ∀ a,dot (v (B.D d)) (y a)=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  obtain ⟨EI,EW,ext,mem,inj,sep0,_⟩ := B.rank_guard_triple_general_stage P i j ij d₀ iz jz tri ind K0 sp y yl
  let Ac := entryJoin3 (B.A i) (B.A j) (fun _ : Fin 1=>B.D d₀)
  let E := B.guardTriangleNormals P i j d₀
  let Lc := L
  let D := B.D d
  have da : ∀ a,D≠Ac a := sep0 _ (B.da d i) (B.da d j) (fun h=>d0 (B.di h.symm))
  have egd a : dot (E a) (v D)=0 :=
    ext _ qd dd (fun t=>B.ed i t.succ d) (fun t=>B.ed j t.succ d) a
  have egg a : dot (E a) (v (B.D g))=0 :=
    ext _ qg dg (fun t=>B.ed i t.succ g) (fun t=>B.ed j t.succ g) a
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
  have sep U (ui : ∀ a,U≠B.A i a) (uj : ∀ a,U≠B.A j a) (ug : U≠B.D d₀) (ud : U≠D) b : U≠A' b :=
    Fin.addCases (motive:=fun b=>U≠A' b)
      (fun b=>by simpa only [A',append_reserved_owner_left] using sep0 U ui uj ug b)
      (fun _=>by simpa only [A',append_reserved_owner_right] using ud) b
  let geo z b := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun _ : Fin 1=>⟨z,b⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have tp z b a : dot (v (B.A z b)) (P.cov a).pk.val=0 := by
    simpa only [Fin.addCases_left] using (geo z b).2.1 0 (Fin.castAdd f a)
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have WD a : dot (P.W0 a) (v D)=0 := geom.2.1 _ (B.dm d) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm d)) a
  have eRaw a b : dot (E a) (v (B.A k b))=0 := ext _ ((dot_comm _ _).trans (tp k b j))
    ((dot_comm _ _).trans (B.ed k b d₀)) (fun t=>B.ao i k (Ne.symm ki) t.succ b)
    (fun t=>B.ao j k (Ne.symm kj) t.succ b) a
  have ek a : dot (E a) (P.cov k).pk.val=0 := ext _ qk dk (fun b=>tp i b.succ k) (fun b=>tp j b.succ k) a
  have my z b a : dot (v (B.A z b)) (y a)=0 := by
    simpa only [Fin.addCases_right] using (geo z b).2.1 0 (Fin.natAdd B.q a)
  have ey a b : dot (E a) (y b)=0 := ext _ (qy b) (dy b) (fun t=>my i t.succ b) (fun t=>my j t.succ b) a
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
    have pa z (zk : z≠k) a b : B.A z a≠M b :=
      apart _ (B.dis z k zk a) (Ne.symm (B.da g z a)) b
    have g0M : ∀ b,B.D d₀≠M b := apart _ (B.da d₀ k) (fun e=>g0 (B.di e))
    have old a b : Ac a≠M b := by
      exact Ne.symm (sep0 _ (fun t=>Ne.symm (pa i (Ne.symm ki) t b))
        (fun t=>Ne.symm (pa j (Ne.symm kj) t b)) (Ne.symm (g0M b)) a)
    have ye := B.guard_triangle_historical_cross P i j d₀ iz jz tri R' δ ds Y
      (pa i (Ne.symm ki)) (pa j (Ne.symm kj)) g0M sp
    let ξ := fun t=>φ t+J
    have xs : StrictSteps ξ := fun t=>Nat.add_lt_add_right (fs t) J
    have clock : (fun t=>τ (ξ t))=(fun t=>R'.σ (δ t)) := by
      funext t
      have e := clk t
      change R'.σ (δ t)=τ (act.σ (φ t)) at e
      rw [time] at e
      exact e.symm
    let raw := fun t=>coordinates (fun a=>Z (τ t) (Ac a)) (Lc.θ (σ t))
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
      (Y.polar _ (B.dm d) (apart _ (B.da d k) (fun e=>gd (B.di e.symm))) (B.dz d))
    exact mix Y.val ye yg a
  exact B.history_one_cover_guard_line_closes_with_lineage k i ki g P K0 sp y yl (by omega)
    L' m' i' (fun a=>sep _ (B.fa a i) (B.fa a j) (Ne.symm (B.df d₀ a)) (Ne.symm (B.df d a)))
    (fun u=>sep _ (B.dis k i ki u) (B.dis k j kj u) (Ne.symm (B.da d₀ k u)) (Ne.symm (B.da d k u)))
    (sep _ (B.da g i) (B.da g j) (fun h=>g0 (B.di h.symm)) (fun h=>gd (B.di h)))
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
