import AWGNTwelfthRankFourOpposedFamilyPacket
import AWGNStableGroupsAfterOpposedSponsorsSix
import AWGNAnyOrthogonalThreeFamilyFullSpanSix
import AWGNDualCenteredPhysicalSimplexOpposedHistoryFiveSixResidual
import AWGNCenteredSimplexRatesRebase

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 24000000 in
theorem RankFourOpposedFamilyPacket.retained_opposed_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : TenthOpposedInitialBlendSixResidual B i j P y} {I : Fin 2→Fin B.q}
    (R0 : RankFourOpposedFamilyPacket H I) (ii : Function.Injective I)
    (ni : ∀ k,I k≠i) (nj : ∀ k,I k≠j)
    (r k : Fin 2) (rk : r≠k) (rank : (B.k i+B.k j)+(B.k (I r)+B.k (I k))=4)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a))
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r₀ : R) (r₀p : 0<r₀) (old : (P.cov i).pk.val=(fun a=> -(r₀*(P.cov j).pk.val a)))
    (rz : (P.cov (I r)).pk.weight=0) (kz : (P.cov (I k)).pk.weight=0)
    (c : R) (cp : 0<c) (opp : ∀ a,(P.cov (I r)).pk.val a+c*(P.cov (I k)).pk.val a=0) :
    let τ := fun t=>R0.σ t+H.J
    let U := fun t=>coordinates (fun a=>Z (τ t) (B.opposedSites i j a)) (H.α (R0.σ t))
    let Q := fun t=>orthogonalResidual (fun a=>P.W (τ t) (R0.head.p a)) (R0.head.hp t) (U t)
    (∀ a,RealConverges (fun t=>Q t a) 0) →
    (∀ u a,RealConverges (fun t=>Z (τ t) (B.F u) a) 0) →
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  intro τ U Q zero finite
  classical
  let good := fun D=>D∈base
  let A := B.opposedSites i j
  let pc := fun u=>(P.cov u).pk
  let C := fun u=>B.A (I u)
  let E := B.opposedProbes i j (pc j).val
  let G := B.opposedProbes (I r) (I k) (pc (I k)).val
  let N := B.opposedSites (I r) (I k)
  have ne : I r≠I k := fun e=>rk (ii e)
  have rs : StrictSteps τ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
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
  have em u (a : Fin 2) (b : Fin (B.k (I a))) : dot (E u) (v (C a b.succ))=0 := by
    refine Fin.cases (motive:=fun u=>dot (E u) (v (C a b.succ))=0) ?_ ?_ u
    · rw [dot_comm]
      simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_zero,C,Fin.addCases_left] using (gg (I a)).2.1 b (Fin.castAdd f j)
    · intro u
      refine Fin.addCases (motive:=fun u=>dot (E u.succ) (v (C a b.succ))=0) ?_ ?_ u
      · intro u
        simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao i (I a) (Ne.symm (ni a)) u.succ b.succ
      · intro u
        simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao j (I a) (Ne.symm (nj a)) u.succ b.succ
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
  have Eg u a : dot (E u) (G a)=0 := Fin.cases (motive:=fun a=>dot (E u) (G a)=0) (H.pOther u (I k) (ni k) (nj k))
    (fun a=>Fin.addCases (motive:=fun a=>dot (E u) (Tail a)=0)
      (fun a=>by simpa only [Tail,joinVectors,Fin.addCases_left] using em u r a)
      (fun a=>by simpa only [Tail,joinVectors,Fin.addCases_right] using em u k a) a) a
  let oldD := (pc j).val
  let coreAr : Fin 2→Nat := Fin.cases (B.k i+1) (fun _=>B.k j+1)
  let core : (u : Fin 2)→Fin (coreAr u)→CentroidBlock m := Fin.cases (motive:=fun u=>Fin (coreAr u)→CentroidBlock m) (B.A i) (fun _=>B.A j)
  let coreL : (u : Fin 2)→Fin (coreAr u)→R := Fin.cases (motive:=fun u=>Fin (coreAr u)→R) (B.l i) (fun _=>B.l j)
  have span x (xw : ∀ u,dot (P.W0 u) x=0) (xg : ∀ u,dot (G u) x=0)
      (xc : ∀ u a,dot (v (core u a)) x=0) (xd : dot oldD x=0) : x=(fun _=>0) := by
    apply any_orthogonal_three_family_full_span_six (by omega) P.W0 E G geo.1 H.pInd Gi H.pW Gw Eg x xw _ xg
    exact fun u=>Fin.cases (motive:=fun u=>dot (E u) x=0) xd
      (fun u=>Fin.addCases (motive:=fun u=>dot (E u.succ) x=0)
        (fun u=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using (show dot (v (B.A i u.succ)) x=0 from xc 0 u.succ))
        (fun u=>by simpa only [E,TenthLowFamilyLabelsSixResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using (show dot (v (B.A j u.succ)) x=0 from xc 1 u.succ)) u) u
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
  let plus := (HistoricalGuardSponsor.ofCover (pc i) (B.am i) sp oldD r₀ r₀p iz old).along τ rs
  let minus := (HistoricalGuardSponsor.ofCover (pc j) (B.am j) sp (fun a=> -oldD a) 1 (by grind only) jz
    (by funext a;change oldD a= -(1* -oldD a);grind only)).along τ rs
  let b : Fin 1→Nat := fun _=>(B.k i+1)+B.k j
  let Aold : (u : Fin 1)→Fin (b u+1)→CentroidBlock m := fun _=>A
  let α : Nat→(u : Fin 1)→Fin (b u+1)→R := fun t _=>H.α (R0.σ t)
  have an a b : A a≠N b := Fin.addCases (motive:=fun a=>A a≠N b)
    (fun a=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using (NA i (Ne.symm (ni r)) (Ne.symm (ni k)) a b))
    (fun a=>by simpa only [A,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using (NA j (Ne.symm (nj r)) (Ne.symm (nj k)) a b)) a
  have fn u a : B.F u≠N a := Fin.addCases (motive:=fun a=>B.F u≠N a)
    (fun a=>by simpa only [N,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_left] using B.fa u (I r) a)
    (fun a=>by simpa only [N,TenthLowFamilyLabelsSixResidual.opposedSites,Fin.addCases_right] using B.fa u (I k) a) a
  have cg u : ∀ j,good (core u j) := Fin.cases (motive:=fun u=>∀ j,good (core u j)) (B.am i) (fun _=>B.am j) u
  have cz u : ∀ j,ω (core u j)=0 := Fin.cases (motive:=fun u=>∀ j,ω (core u j)=0) (B.az i) (fun _=>B.az j) u
  have cn u : ∀ a l,core u a≠N l := Fin.cases (motive:=fun u=>∀ a l,core u a≠N l)
    (NA i (Ne.symm (ni r)) (Ne.symm (ni k))) (fun _=>NA j (Ne.symm (nj r)) (Ne.symm (nj k))) u
  have cp' u : ∀ a,0<coreL u a := Fin.cases (motive:=fun u=>∀ a,0<coreL u a) (B.lp i) (fun _=>B.lp j) u
  have clz u : coordinates (fun a=>v (core u a)) (coreL u)=(fun _=>0) :=
    Fin.cases (motive:=fun u=>coordinates (fun a=>v (core u a)) (coreL u)=(fun _=>0)) (B.lz i) (fun _=>B.lz j) u
  obtain ⟨out⟩ := stable_groups_after_opposed_sponsors_six b coreAr Wτ P.W0 (fun a b=>Lτ _ _ (P.WL a b)) Zτ P.o good
    sτ K P.H P.Q P.S P.G (fun t=>sp (τ t)) fr N NM NN G act Aold (fun _=>H.mem) (fun _=>an)
    (fun a b ne=>(ne (Subsingleton.elim _ _)).elim) α
    (fun t u a=>le_of_lt (H.pos (R0.σ t) a)) (fun t _=>H.mass (R0.σ t)) (fun _=>R0.head) (fun _=>zero)
    B.F B.fm B.fi fn (fun u _=>H.fdis u) finite core cg v ω cz cn coreL cp' clz oldD plus minus
    (NA i (Ne.symm (ni r)) (Ne.symm (ni k))) (NA j (Ne.symm (nj r)) (Ne.symm (nj k)))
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
