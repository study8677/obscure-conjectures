import AWGNFourteenthHistoryTwoCoversGuardLineFullClosure
import AWGNPreparedGuardSponsorRay
import AWGNFourteenthRankFourPureThenHeadGuardLineCloses

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_pure_then_head_guard_with_two_covers_guard_line {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k l : Fin B.q) (ki : k≠i) (kj : k≠j) (li : l≠i) (lj : l≠j) (kl : k≠l) (d g : Fin B.b) (gd : g≠d)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : (B.k i+B.k j)+(B.k k+B.k l)=4)
    (H : FourteenthOpposedInitialBlendSevenResidual B i j P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn ((H.stageAfter sp 0).castSites (by omega :
      (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)) P.W0 ω v σ)
    (xz : X.weight=0) (u : R) (up : 0<u) (opp : ∀ a,X.val a+u*v (B.D d) a=0)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0) (r : R) (rp : 0<r)
    (first : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a=0)
    (qg : ∀ z,dot (P.cov j).pk.val (v (B.D z))=0)
    (gk : dot (v (B.D d)) (P.cov k).pk.val=0) (gl : dot (v (B.D d)) (P.cov l).pk.val=0)
    (gg : dot (v (B.D d)) (v (B.D g))=0)
    (gy : ∀ a,dot (v (B.D d)) (y a)=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  let A := B.opposedSites i j
  let E := B.opposedProbes i j (P.cov j).pk.val
  let L := H.stageAfter sp 0
  have ar : (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1 := by omega
  let Ac := fun a : Fin ((B.k i+B.k j+1)+1)=>A (Fin.cast ar.symm a)
  let Lc := L.castSites ar
  have mem a : Ac a∈base := H.mem _
  have inj : Function.Injective Ac := fun _ _ h=>Fin.ext (congrArg (fun a : Fin ((B.k i+1)+(B.k j+1))=>a.val) (H.inj h))
  let D := B.D d
  have da a : D≠Ac a := Fin.addCases (motive:=fun a=>D≠A a)
    (fun a=>by simpa only [A,D,opposedSites,Fin.addCases_left] using B.da d i a)
    (fun a=>by simpa only [A,D,opposedSites,Fin.addCases_right] using B.da d j a) (Fin.cast ar.symm a)
  have eg (d' : Fin B.b) a : dot (E a) (v (B.D d'))=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (v (B.D d'))=0) (qg d')
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.D d'))=0)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d')
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d') a) a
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
    H.pInd H.pW D (B.dm d) da (B.dz d) dp (eg d) u up xz cancel P.iw P.iv
  let τ := fun t=>Lc.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences Lc.σ σ Lc.ss ss
  let L' := act.unbaseSixResidual (fr:=P.frame) τ ts
  let E' := joinVectors E (fun _ : Fin 1=>v D)
  let A' := appendReservedOwner Ac D
  have m' a : A' a∈base := Fin.addCases (motive:=fun a=>A' a∈base)
    (fun a=>by simpa only [A',append_reserved_owner_left] using mem a)
    (fun _=>by simpa only [A',append_reserved_owner_right] using B.dm d) a
  have i' : Function.Injective A' := append_reserved_owner_injective Ac D inj (fun a=>Ne.symm (da a))
  have sep U (ui : ∀ a,U≠B.A i a) (uj : ∀ a,U≠B.A j a) (ud : U≠D) b : U≠A' b := by
    refine Fin.addCases (motive:=fun b=>U≠A' b) ?_ ?_ b
    · intro b
      rw [show A' (Fin.castAdd 1 b)=A (Fin.cast ar.symm b) by
        simp only [A',append_reserved_owner_left,Ac]]
      exact Fin.addCases (motive:=fun b=>U≠A b)
        (fun a=>by simpa only [A,opposedSites,Fin.addCases_left] using ui a)
        (fun a=>by simpa only [A,opposedSites,Fin.addCases_right] using uj a) (Fin.cast ar.symm b)
    · exact fun _=>by simpa only [A',append_reserved_owner_right] using ud
  let geo z b := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun _ : Fin 1=>⟨z,b⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have tp z b a : dot (v (B.A z b)) (P.cov a).pk.val=0 := by
    simpa only [Fin.addCases_left] using (geo z b).2.1 0 (Fin.castAdd f a)
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have WD a : dot (P.W0 a) (v D)=0 := geom.2.1 _ (B.dm d) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm d)) a
  have eRaw z (zi : z≠i) (zj : z≠j) a b : dot (E a) (v (B.A z b))=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (v (B.A z b))=0) ((dot_comm _ _).trans (tp z b j))
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.A z b))=0)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao i z (Ne.symm zi) a.succ b)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao j z (Ne.symm zj) a.succ b) a) a
  have mix (y : Fin (n+7)→R) (e : ∀ a,dot (E a) y=0) (g : dot (v D) y=0) a : dot (E' a) y=0 :=
    Fin.addCases (motive:=fun a=>dot (E' a) y=0)
      (fun a=>by simpa only [E',joinVectors,Fin.addCases_left] using e a)
      (fun _=>by simpa only [E',joinVectors,Fin.addCases_right] using g) a
  have wi := AwgnFieldProjection.independent_orthogonal_join E (fun _ : Fin 1=>v D) H.pInd di (fun a _=>eg d a)
  have ww a b : dot (P.W0 a) (E' b)=0 := (dot_comm _ _).trans
    (mix _ (fun b=>(dot_comm _ _).trans (H.pW a b)) ((dot_comm _ _).trans (WD a)) b)
  have cross (p : Fin B.q) (hp : p=k∨p=l) (R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.activatesOneSites p g) (B.activatesOneProbes p g))
      (δ : Nat→Nat) (ds : StrictSteps δ)
      (Y : HistoricalCompactOn R' P.W0 ω v δ) (φ : Nat→Nat) (fs : StrictSteps φ)
      (clk : ∀ t,R'.σ (δ t)=L'.σ (φ t)) a : dot (E' a) Y.val=0 := by
    let M := B.activatesOneSites p g
    have apart U (uk : ∀ a,U≠B.A p a) (ug : U≠B.D g) b : U≠M b :=
      Fin.addCases (motive:=fun b=>U≠M b)
        (fun a=>by simpa only [M,activatesOneSites,Fin.addCases_left] using uk a)
        (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using ug) b
    have pi : p≠i := hp.elim (fun e=>e.symm ▸ ki) (fun e=>e.symm ▸ li)
    have pj : p≠j := hp.elim (fun e=>e.symm ▸ kj) (fun e=>e.symm ▸ lj)
    have pa z (zk : z≠p) a b : B.A z a≠M b :=
      apart _ (B.dis z p zk a) (Ne.symm (B.da g z a)) b
    have old a b : Ac a≠M b := Fin.addCases (motive:=fun a=>A a≠M b)
      (fun a=>by simpa only [A,opposedSites,Fin.addCases_left] using pa i (Ne.symm pi) a b)
      (fun a=>by simpa only [A,opposedSites,Fin.addCases_right] using pa j (Ne.symm pj) a b)
      (Fin.cast ar.symm a)
    have ye := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P R' δ ds Y i j
      (pa i (Ne.symm pi)) (pa j (Ne.symm pj)) iz jz r rp first sp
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
      (Y.polar _ (B.dm d) (apart _ (B.da d p) (fun e=>gd (B.di e.symm))) (B.dz d))
    exact mix Y.val ye yg a
  exact B.history_two_covers_guard_line_full_closure k l kl g P K0 sp y yl (by omega)
    L' m' i' (fun a=>sep _ (B.fa a i) (B.fa a j) (Ne.symm (B.df d a)))
    (fun u=>sep _ (B.dis k i ki u) (B.dis k j kj u) (Ne.symm (B.da d k u)))
    (fun u=>sep _ (B.dis l i li u) (B.dis l j lj u) (Ne.symm (B.da d l u)))
    (sep _ (B.da g i) (B.da g j) (fun h=>gd (B.di h)))
    wi ww (fun a b=>mix _ (H.pY · b) (gy b) a)
    (fun a b=>mix _ (fun a=>eRaw k ki kj a b) ((dot_comm _ _).trans (B.ed k b d)) a)
    (fun a b=>mix _ (fun a=>eRaw l li lj a b) ((dot_comm _ _).trans (B.ed l b d)) a)
    (mix _ (fun a=>H.pOther a k ki kj) gk) (mix _ (fun a=>H.pOther a l li lj) gl) (mix _ (eg g) gg) cross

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
