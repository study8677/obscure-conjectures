import AWGNPreparedBlockCardReindex
import AWGNTwelfthRankThreeAllGuardFamilyPacket
import AWGNStableGroupsAfterPositiveAggregate
import AWGNAnyOrthogonalThreeFamilyFullSpanSix
import AWGNDualCenteredPhysicalSimplexOpposedHistoryFiveSixResidual
import AWGNCenteredSimplexRatesRebase

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 24000000 in
theorem RankThreeAllGuardFamilyPacket.retained_opposed_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : LowAllGuardsInitialActivationSixResidual B i j P y} {I : Fin 2→Fin B.q}
    (R0 : RankThreeAllGuardFamilyPacket H I) (ii : Function.Injective I)
    (ni : ∀ k,I k≠i)
    (r k : Fin 2) (rk : r≠k) (rank : B.k i+(B.k (I r)+B.k (I k))=3) (hb : B.b=2)
    (guardOr : ∀ a,dot (v (B.D a)) (P.cov (I k)).pk.val=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a))
    (iz : (P.cov i).pk.weight=0)
    (r₀ : Fin B.b→R) (r₀p : ∀ a,0<r₀ a)
    (old : (P.cov i).pk.val=(fun a=> -(coordinates (fun j=>v (B.D j)) r₀ a)))
    (rz : (P.cov (I r)).pk.weight=0) (kz : (P.cov (I k)).pk.weight=0)
    (c : R) (cp : 0<c) (opp : ∀ a,(P.cov (I r)).pk.val a+c*(P.cov (I k)).pk.val a=0) :
    let τ := fun t=>H.stage.σ (R0.σ t)
    let U := fun t=>coordinates (fun a=>Z (τ t) (B.activatesAllSites i a)) (H.stage.θ (R0.σ t))
    let Q := fun t=>orthogonalResidual (fun a=>P.W (τ t) (R0.head.p a)) (R0.head.hp t) (U t)
    (∀ a,RealConverges (fun t=>Q t a) 0) →
    (∀ u a,RealConverges (fun t=>Z (τ t) (B.F u) a) 0) →
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  intro τ U Q zero finite
  classical
  let good := fun D=>D∈base
  let A := B.activatesAllSites i
  let pc := fun u=>(P.cov u).pk
  let C := fun u=>B.A (I u)
  let E := B.activatesAllProbes i
  let G := B.opposedProbes (I r) (I k) (pc (I k)).val
  let N := B.opposedSites (I r) (I k)
  have ne : I r≠I k := fun e=>rk (ii e)
  have rs : StrictSteps τ := strict_steps_compose_sequences H.stage.σ R0.σ H.stage.ss R0.ss
  let Lτ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H τ rs
  let Wτ := fun t=>P.W (τ t)
  let Zτ := fun t=>Z (τ t)
  let sτ := fun t=>s (τ t)
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ rs P.frame
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have gg := fun u=>simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k u)=>⟨u,a.succ⟩) id (fun t=>Nat.lt_succ_self t) pc y yl P.iw P.iv
  have tz u a b : dot (P.W0 u) (v (B.A a b))=0 := geo.2.1 _ (B.am a b) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am a b)) u
  have em u (a : Fin 2) (b : Fin (B.k (I a))) : dot (E u) (v (C a b.succ))=0 :=
    Fin.addCases (motive:=fun u=>dot (E u) (v (C a b.succ))=0)
      (fun u=>by simpa only [E,TenthLowFamilyLabelsSixResidual.activatesAllProbes,joinVectors,Fin.addCases_left] using B.ao i (I a) (Ne.symm (ni a)) u.succ b.succ)
      (fun j=>by simpa only [E,TenthLowFamilyLabelsSixResidual.activatesAllProbes,joinVectors,Fin.addCases_right,dot_comm] using B.ed (I a) b.succ j) u
  have ep a : dot (E a) (pc (I k)).val=0 := Fin.addCases (motive:=fun a=>dot (E a) (pc (I k)).val=0)
    (fun a=>by simpa only [E,TenthLowFamilyLabelsSixResidual.activatesAllProbes,joinVectors,Fin.addCases_left,Fin.addCases_left] using (gg i).2.1 a (Fin.castAdd f (I k)))
    (fun j=>by simpa only [E,TenthLowFamilyLabelsSixResidual.activatesAllProbes,joinVectors,Fin.addCases_right] using guardOr j) a
  let Tail := joinVectors (fun a : Fin (B.k (I r))=>v (C r a.succ)) (fun a : Fin (B.k (I k))=>v (C k a.succ))
  let q := (pc (I k)).val
  have qt u : dot q (Tail u)=0 := by
    refine Fin.addCases (motive:=fun u=>dot q (Tail u)=0) ?_ ?_ u
    · intro u;rw [dot_comm]
      simpa only [Tail,joinVectors,Fin.addCases_left,C,q,Fin.addCases_left] using (gg (I r)).2.1 u (Fin.castAdd f (I k))
    · intro u;rw [dot_comm]
      simpa only [Tail,joinVectors,Fin.addCases_right,C,q,Fin.addCases_left] using (gg (I k)).2.1 u (Fin.castAdd f (I k))
  have qp : 0<dot q q := by
    have H := AwgnFieldProjection.dot_self_nonneg q
    apply Classical.byContradiction
    intro bad
    obtain ⟨u,hu⟩ := physical_covering_val_nonzero_of_weight_zero (pc (I k)) kz
    exact hu (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) u)
  have gt : CoordinateIndependent Tail := AwgnFieldProjection.independent_orthogonal_join _ _
    (B.tail_independent (I r)) (B.tail_independent (I k)) (fun a b=>B.ao (I r) (I k) ne a.succ b.succ)
  have Gi : CoordinateIndependent G := independent_orthogonal_cons q Tail qp gt qt
  have Gw u a : dot (P.W0 u) (G a)=0 := Fin.cases (motive:=fun a=>dot (P.W0 u) (G a)=0) ((pc (I k)).Wval u)
    (fun a=>Fin.addCases (motive:=fun a=>dot (P.W0 u) (Tail a)=0)
      (fun a=>by simpa only [Tail,joinVectors,Fin.addCases_left] using tz u (I r) a.succ)
      (fun a=>by simpa only [Tail,joinVectors,Fin.addCases_right] using tz u (I k) a.succ) a) a
  have Eg u a : dot (E u) (G a)=0 := Fin.cases (motive:=fun a=>dot (E u) (G a)=0) (ep u)
    (fun a=>Fin.addCases (motive:=fun a=>dot (E u) (Tail a)=0)
      (fun a=>by simpa only [Tail,joinVectors,Fin.addCases_left] using em u r a)
      (fun a=>by simpa only [Tail,joinVectors,Fin.addCases_right] using em u k a) a) a
  let oldD := coordinates (fun j=>v (B.D j)) r₀
  let coreAr : Fin 1→Nat := fun _=>B.k i+1
  let core : (u : Fin 1)→Fin (coreAr u)→CentroidBlock m := fun _=>B.A i
  let coreL : (u : Fin 1)→Fin (coreAr u)→R := fun _=>B.l i
  have span x (xw : ∀ u,dot (P.W0 u) x=0) (xg : ∀ u,dot (G u) x=0)
      (xc : ∀ u a,dot (v (core u a)) x=0) (xd : ∀ j,dot (v (B.D j)) x=0) : x=(fun _=>0) := by
    apply any_orthogonal_three_family_full_span_six (by omega) P.W0 E G geo.1 H.pInd Gi H.pW Gw Eg x xw _ xg
    exact fun u=>Fin.addCases (motive:=fun u=>dot (E u) x=0)
      (fun u=>by simpa only [E,TenthLowFamilyLabelsSixResidual.activatesAllProbes,joinVectors,Fin.addCases_left] using xc 0 u.succ)
      (fun j=>by simpa only [E,TenthLowFamilyLabelsSixResidual.activatesAllProbes,joinVectors,Fin.addCases_right] using xd j) u
  have NA l (nlr : l≠I r) (nlk : l≠I k) u a : B.A l u≠N a := by
    refine Fin.addCases (motive:=fun a=>B.A l u≠N a) ?_ ?_ a
    · intro a;simpa only [N,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using B.dis l (I r) nlr u a
    · intro a;simpa only [N,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using B.dis l (I k) nlk u a
  have NN : Function.Injective N := fin_join_injective_disjoint _ _ (B.ai (I r)) (B.ai (I k)) (B.dis (I r) (I k) ne)
  have NM a : good (N a) := Fin.addCases (motive:=fun a=>good (N a))
    (fun a=>by simpa only [N,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using B.am (I r) a)
    (fun a=>by simpa only [N,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using B.am (I k) a) a
  let pr := (pc (I r)).rebase τ rs
  let pk := (pc (I k)).rebase τ rs
  obtain ⟨Rr⟩ := (P.cov (I r)).centered P.WL P.frame (B.am (I r)) rz (B.lp (I r)) (B.lm (I r)) (B.lz (I r))
    (fun a=>P.iv _ (B.am (I r) a))
  obtain ⟨Rk⟩ := (P.cov (I k)).centered P.WL P.frame (B.am (I k)) kz (B.lp (I k)) (B.lm (I k)) (B.lz (I k))
    (fun a=>P.iv _ (B.am (I k) a))
  obtain ⟨J,θ,g,cal,gp,θp,θm,rate,probe,small,sr,hist,room,calL⟩ :=
    dual_centered_physical_simplex_opposed_history_fiveSixResidual Wτ P.W0 (fun a b=>Lτ _ _ (P.WL a b)) Zτ P.o good sτ
      K P.H P.Q P.S P.G K0 (fun t=>sp (τ t)) fr (C r) (C k) (B.am (I r)) (B.am (I k)) NN v pr pk
      (Rr.along τ rs) (Rk.along τ rs) c cp opp rz kz Gi
  let act : ActivatedSimplexGuards Wτ Zτ P.o good sτ K P.H P.Q P.S P.G fr N G :=
    ⟨(fun t=>t+J),(fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J),θ,θp,θm,rate,probe,g,gp,small,sr,hist,cal,calL,room⟩
  let sponsor := (HistoricalGuardSponsor.ofCover (pc i) (B.am i) sp oldD 1 (by grind only) iz (by simpa only [Lean.Grind.Semiring.one_mul] using old)).along τ rs
  have gd d a : B.D d≠N a := Fin.addCases (motive:=fun a=>B.D d≠N a)
    (fun a=>by simpa only [N,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using B.da d (I r) a)
    (fun a=>by simpa only [N,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using B.da d (I k) a) a
  have an a b : A a≠N b := Fin.addCases (motive:=fun a=>A a≠N b)
    (fun a=>by simpa only [A,TenthLowFamilyLabelsSixResidual.activatesAllSites,Fin.addCases_left] using (NA i (Ne.symm (ni r)) (Ne.symm (ni k)) a b))
    (fun a=>by simpa only [A,TenthLowFamilyLabelsSixResidual.activatesAllSites,Fin.addCases_right] using gd a b) a
  have fn u a : B.F u≠N a := Fin.addCases (motive:=fun a=>B.F u≠N a)
    (fun a=>by simpa only [N,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using B.fa u (I r) a)
    (fun a=>by simpa only [N,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using B.fa u (I k) a) a
  have qcast : (B.k i+B.b)+1=(B.k i+1)+B.b := by omega
  let b : Fin 1→Nat := fun _=>B.k i+B.b
  let Aold : (u : Fin 1)→Fin (b u+1)→CentroidBlock m := fun _ a=>A (Fin.cast qcast a)
  let α : Nat→(u : Fin 1)→Fin (b u+1)→R := fun t _ a=>H.stage.θ (R0.σ t) (Fin.cast qcast a)
  let P0 (j : Fin 1) := R0.head.reindexCard qcast
  have pz (j : Fin 1) a : RealConverges (fun t=>orthogonalResidual (fun k=>Wτ t ((P0 j).p k))
      ((P0 j).hp t) (coordinates (fun k=>Zτ t (Aold j k)) (α t j)) a) 0 := by
    unfold P0
    exact R0.head.zero_reindexCard qcast zero a
  obtain ⟨out⟩ := stable_groups_after_positive_aggregate_six b coreAr Wτ P.W0 (fun a b=>Lτ _ _ (P.WL a b)) Zτ P.o good
    sτ K P.H P.Q P.S P.G (fun t=>sp (τ t)) fr N NM NN G act Aold (fun _ a=>H.mem (Fin.cast qcast a)) (fun _ a=>an (Fin.cast qcast a))
    (fun a b ne=>(ne (Subsingleton.elim _ _)).elim) α
    (fun t u a=>le_of_lt (H.stage.tp (R0.σ t) (Fin.cast qcast a)))
    (fun t _=>(cast_fin_sum qcast (H.stage.θ (R0.σ t))).trans (H.stage.tm (R0.σ t))) P0 pz
    B.F B.fm B.fi fn (fun u _ a=>H.fdis u (Fin.cast qcast a)) finite core (fun _=>B.am i) v ω (fun _=>B.az i)
    (fun _=>NA i (Ne.symm (ni r)) (Ne.symm (ni k))) coreL (fun _=>B.lp i) (fun _=>B.lz i)
    B.D B.dm B.dz gd r₀ r₀p
    sponsor (NA i (Ne.symm (ni r)) (Ne.symm (ni k)))
    span (fun D h=>Lτ _ _ (P.iw D h)) (fun D h j=>Lτ _ _ (P.iv D h j))
  exact ⟨⟨fun t=>τ (out.σ t),strict_steps_compose_sequences τ out.σ rs out.ss,
    out.arity,out.A,out.ag,out.aa,out.af,out.α,out.ap,out.am,out.edges⟩⟩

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
