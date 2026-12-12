import AWGNStableGroupWitnessFromHead
import AWGNTwelfthRankThreeAllGuardFamilyPacket
import AWGNPreparedAndCenteredOpposedClosedSix
import AWGNAnyOrthogonalThreeFamilyFullSpanSix
import AWGNStableGroupsAfterLastGuard

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 24000000 in
theorem RankThreeAllGuardFamilyPacket.mixed_opposed_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {H : LowAllGuardsInitialActivationSixResidual B i j P y} {I : Fin 2→Fin B.q}
    (R0 : RankThreeAllGuardFamilyPacket H I) (ii : Function.Injective I)
    (ni : ∀ k,I k≠i)
    (r k : Fin 2) (rk : r≠k) (rank : B.k i+(B.k (I r)+B.k (I k))=3) (hb : B.b=2)
    (guardOr : ∀ a,dot (v (B.D a)) (P.cov (I r)).pk.val=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a))
    (wz : R0.Ω=0) (rz : (P.cov (I r)).pk.weight=0)
    (c : R) (cp : 0<c) (opp : R0.x=(fun a=> -(c*(P.cov (I r)).pk.val a))) :
    let τ := fun t=>H.stage.σ (R0.σ t)
    let U := fun t=>coordinates (fun a=>Z (τ t) (B.activatesAllSites i a)) (H.stage.θ (R0.σ t))
    let Q := fun t=>orthogonalResidual (fun a=>P.W (τ t) (R0.head.p a)) (R0.head.hp t) (U t)
    let pc := fun u=>(P.cov (I u)).pk
    let V := fun t=>coordinates (fun a=>Z (τ t) (B.A (I r) a)) ((pc r).α (τ t))
    let Rf := fun t=>orthogonalResidual (fun a=>P.W (τ t) ((pc r).p a)) ((pc r).h (τ t)) (V t)
    RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (Q t) (Rf t)) K →
    (∀ a,RealConverges (fun t=>orthogonalResidual (fun j=>P.W (τ t) ((pc k).p j))
      ((pc k).h (τ t)) (coordinates (fun j=>Z (τ t) (B.A (I k) j)) ((pc k).α (τ t))) a) 0) →
    (∀ u a,RealConverges (fun t=>Z (τ t) (B.F u) a) 0) →
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
  intro τ U Q pc V Rf rel zero finite
  classical
  let good := fun D=>D∈base
  let A := B.activatesAllSites i
  let E := B.activatesAllProbes i
  let C := fun u=>B.A (I u)
  let q := (pc r).val
  let Tr := fun a : Fin (B.k (I r))=>v (C r a.succ)
  let Tk := fun a : Fin (B.k (I k))=>v (C k a.succ)
  let D := joinVectors E Tr
  let Rf' : Fin ((B.k i+B.b+B.k (I r))+1)→Fin (n+6)→R := Fin.cases q D
  have gn := physical_covering_val_nonzero_of_weight_zero (pc r) rz
  have qp : 0<dot q q := by
    have U := AwgnFieldProjection.dot_self_nonneg q
    apply Classical.byContradiction
    intro e
    obtain ⟨j,ne⟩ := gn
    exact ne (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) j)
  have nz : ∃ j,R0.x j≠0 := by
    obtain ⟨j,ne⟩ := gn
    refine ⟨j,fun e=>ne ?_⟩
    have J := congrFun opp j
    change q j=0
    change R0.x j= -(c*q j) at J
    rw [e] at J
    have I := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show c≠0 by grind only)
    have G := congrArg (fun z:R=>z*(1/c)) J
    grind only
  have gg := fun u=>simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k (I u))=>⟨I u,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have tz u a b : dot (P.W0 u) (v (C a b))=0 := (physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame).2.1
    _ (B.am (I a) b) _ _ (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am (I a) b)) u
  have EM u (a : Fin 2) (b : Fin (B.k (I a))) : dot (E u) (v (C a b.succ))=0 :=
    Fin.addCases (motive:=fun u=>dot (E u) (v (C a b.succ))=0)
      (fun u=>by simpa only [E,TenthLowFamilyLabelsSixResidual.activatesAllProbes,joinVectors,Fin.addCases_left] using B.ao i (I a) (Ne.symm (ni a)) u.succ b.succ)
      (fun j=>by simpa only [E,TenthLowFamilyLabelsSixResidual.activatesAllProbes,joinVectors,Fin.addCases_right,dot_comm] using B.ed (I a) b.succ j) u
  let gi := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k i)=>⟨i,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have ep a : dot (E a) q=0 := Fin.addCases (motive:=fun a=>dot (E a) q=0)
    (fun a=>by simpa only [q,pc,E,TenthLowFamilyLabelsSixResidual.activatesAllProbes,joinVectors,Fin.addCases_left] using gi.2.1 a (Fin.castAdd f (I r)))
    (fun j=>by simpa only [E,TenthLowFamilyLabelsSixResidual.activatesAllProbes,joinVectors,Fin.addCases_right] using guardOr j) a
  have qV (u : Fin 2) (a : Fin (B.k (I u))) : dot q (v (C u a.succ))=0 := by
    rw [dot_comm]
    simpa only [q,pc,C,Fin.addCases_left] using (gg u).2.1 a (Fin.castAdd f (I r))
  have DI : CoordinateIndependent D := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd
    (B.tail_independent (I r)) (fun u a=>EM u r a)
  have rI : CoordinateIndependent Rf' := independent_orthogonal_cons q D qp DI
    (fun u=>Fin.addCases (motive:=fun u=>dot q (D u)=0)
      (fun u=>by simpa only [D,joinVectors,Fin.addCases_left,dot_comm q] using ep u)
      (fun u=>by simpa only [D,joinVectors,Fin.addCases_right,Tr] using qV r u) u)
  have Rw u a : dot (P.W0 u) (Rf' a)=0 :=
    Fin.cases (motive:=fun a=>dot (P.W0 u) (Rf' a)=0) ((pc r).Wval u)
      (fun a=>Fin.addCases (motive:=fun a=>dot (P.W0 u) (D a)=0)
        (fun a=>by simpa only [D,joinVectors,Fin.addCases_left] using H.pW u a)
        (fun a=>by simpa only [D,joinVectors,Fin.addCases_right,Tr] using tz u r a.succ) a) a
  have Rk a b : dot (Rf' a) (Tk b)=0 :=
    Fin.cases (motive:=fun a=>dot (Rf' a) (Tk b)=0) (qV k b)
      (fun a=>Fin.addCases (motive:=fun a=>dot (D a) (Tk b)=0)
        (fun a=>by simpa only [D,joinVectors,Fin.addCases_left,Tk] using EM a k b)
        (fun a=>by simpa only [D,joinVectors,Fin.addCases_right,Tr,Tk] using B.ao (I r) (I k) (fun e=>rk (ii e)) a.succ b.succ) a) a
  have span z (zw : ∀ u,dot (P.W0 u) z=0) (ze : ∀ u,dot (Rf' u) z=0)
      (zt : ∀ (u : Fin 1) j,dot (v (C k j)) z=0) : z=(fun _=>0) := by
    have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
    exact any_orthogonal_three_family_full_span_six (by omega) P.W0 Rf' Tk geo.1 rI (B.tail_independent (I k))
      Rw (fun u b=>tz u k b.succ) Rk z zw ze (fun a=>zt 0 a.succ)
  have dis u a b : C u a≠A b := by
    refine Fin.addCases (motive:=fun b=>C u a≠A b) ?_ ?_ b
    · intro k;simpa only [A,TenthLowFamilyLabelsSixResidual.activatesAllSites,Fin.addCases_left] using B.dis (I u) i (ni u) a k
    · intro k;simpa only [A,TenthLowFamilyLabelsSixResidual.activatesAllSites,Fin.addCases_right] using Ne.symm (B.da k (I u) a)
  obtain ⟨RR⟩ := (P.cov (I r)).centered P.WL P.frame (B.am (I r)) rz (B.lp (I r)) (B.lm (I r)) (B.lz (I r))
    (fun u=>P.iv _ (B.am (I r) u))
  let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
  obtain ⟨ψ,ps,θ,θp,θm,ed⟩ := prepared_and_centered_opposed_closed_six (fun _ : Fin 1=>B.k (I k))
    P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G K0 sp P.frame A H.mem H.inj 0 E H.stage
    (C r) (B.am (I r)) (B.ai (I r)) (fun a b=>Ne.symm (dis r b a)) v (pc r) rz RR R0.σ R0.ss κ
    (fun t=>compact_weight_positive _ _) Q (wz ▸ R0.wL) R0.x c cp opp nz rI
    (fun _=>C k) (fun _=>B.am (I k)) (fun _ a=>dis k a) (fun _ a=>B.dis (I k) (I r) (fun e=>rk (ii e.symm)) a)
    (fun a b ne=>(ne (Subsingleton.elim _ _)).elim)
    ω (fun _=>B.az (I k)) (fun _=>B.l (I k)) (fun _=>B.lp (I k)) (fun _=>B.lz (I k))
    (fun _=>pc k) B.F B.fm H.fdis (fun u=>B.fa u (I r)) (fun u _=>B.fa u (I k))
    span R0.xL R0.xG rel P.iw P.iv (fun _=>zero) finite
  let M : Fin (((B.k i+1)+B.b)+(B.k (I r)+1))→CentroidBlock m := Fin.addCases A (C r)
  have mg u : good (M u) := Fin.addCases (motive:=fun u=>good (M u)) (fun u=>by simpa only [M,Fin.addCases_left] using H.mem u) (fun u=>by simpa only [M,Fin.addCases_right] using B.am (I r) u) u
  have disM u a : M u≠C k a := Fin.addCases (motive:=fun u=>M u≠C k a)
    (fun u=>by simpa only [M,Fin.addCases_left] using Ne.symm (dis k a u))
    (fun u=>by simpa only [M,Fin.addCases_right] using B.dis (I r) (I k) (fun e=>rk (ii e)) u a) u
  have fM u a : M u≠B.F a := Fin.addCases (motive:=fun u=>M u≠B.F a)
    (fun u=>by simpa only [M,Fin.addCases_left] using Ne.symm (H.fdis a u))
    (fun u=>by simpa only [M,Fin.addCases_right] using Ne.symm (B.fa a (I r) u)) u
  exact stable_group_witness_from_head (fun _ : Fin 1=>B.k (I k)) good Z B.F M (fun _=>C k) mg (fun _=>B.am (I k))
    (fun a _=>disM a) (fun a b ne=>(ne (Subsingleton.elim _ _)).elim) fM (fun _ u a=>Ne.symm (B.fa a (I k) u))
    ψ ps θ (fun t _=>(pc k).α (ψ t)) (fun t j=>le_of_lt (θp t j)) θm
    (fun t _ j=>le_of_lt ((pc k).ap _ _)) (fun t _=>(pc k).am _) ed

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
