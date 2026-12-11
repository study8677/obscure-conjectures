import AWGNTwelfthTwiceActivatedHeadDispatch
import AWGNStableGroupWitnessFromHead
import AWGNTwelfthRankFourGuardFamilyPacket
import AWGNPreparedAndCenteredOpposedClosedSix
import AWGNAnyOrthogonalThreeFamilyFullSpanSix
import AWGNStableGroupsAfterLastGuard

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 24000000 in
theorem HistoricalCompactOn.twice_activated_head_opposed_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    {B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h} {i : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    {P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+6)→R} {I : Fin 2→Fin B.q}
    (e : Fin B.b) (ed : e≠d)
    {act : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (appendReservedOwner (B.activatesOneSites i d) (B.D e))
      (joinVectors (B.activatesOneProbes i d) (fun _ : Fin 1=>v (B.D e)))}
    {σ : Nat→Nat} (R0 : HistoricalCompactOn act P.W0 ω v σ) (ss : StrictSteps σ)
    (ii : Function.Injective I) (ni : ∀ k,I k≠i)
    (ei : CoordinateIndependent (joinVectors (B.activatesOneProbes i d) (fun _ : Fin 1=>v (B.D e))))
    (ew : ∀ a b,dot (P.W0 a) (joinVectors (B.activatesOneProbes i d) (fun _ : Fin 1=>v (B.D e)) b)=0)
    (r k : Fin 2) (rk : r≠k) (rank : B.k i+(B.k (I r)+B.k (I k))=3)
    (guardOr : dot (v (B.D d)) (P.cov (I r)).pk.val=0 ∧ dot (v (B.D e)) (P.cov (I r)).pk.val=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a))
    (wz : R0.weight=0) (rz : (P.cov (I r)).pk.weight=0)
    (c : R) (cp : 0<c) (opp : R0.val=(fun a=> -(c*(P.cov (I r)).pk.val a))) :
    let τ := fun t=>act.σ (σ t)
    let U := fun t=>coordinates (fun a=>Z (τ t) (appendReservedOwner (B.activatesOneSites i d) (B.D e) a)) (act.θ (σ t))
    let Q := fun t=>orthogonalResidual (fun a=>P.W (τ t) (R0.block.p a)) (R0.block.hp t) (U t)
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
  let C := fun u=>B.A (I u)
  let A₀ := B.activatesOneSites i d
  let E₀ := B.activatesOneProbes i d
  let A := appendReservedOwner A₀ (B.D e)
  let E := joinVectors E₀ (fun _ : Fin 1=>v (B.D e))
  have ms u : A u∈base := Fin.addCases (motive:=fun u=>A u∈base)
    (fun u=>by simpa only [A,A₀,append_reserved_owner_left] using
      (Fin.addCases (motive:=fun u=>B.activatesOneSites i d u∈base)
        (fun u=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left] using B.am i u)
        (fun _=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right] using B.dm d) u))
    (fun _=>by simpa only [A,append_reserved_owner_right] using B.dm e) u
  have fs u v : B.F u≠A v := Fin.addCases (motive:=fun v=>B.F u≠A v)
    (fun v=>by simpa only [A,A₀,append_reserved_owner_left] using
      (Fin.addCases (motive:=fun v=>B.F u≠B.activatesOneSites i d v)
        (fun a=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left] using B.fa u i a)
        (fun _=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right] using Ne.symm (B.df d u)) v))
    (fun _=>by simpa only [A,append_reserved_owner_right] using Ne.symm (B.df e u)) v
  have disA u a b : C u a≠A b := by
    refine Fin.addCases (motive:=fun b=>C u a≠A b) ?_ ?_ b
    · intro b
      simp only [A,A₀,append_reserved_owner_left]
      refine Fin.addCases (motive:=fun b=>C u a≠B.activatesOneSites i d b) ?_ ?_ b
      · intro k;simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left] using B.dis (I u) i (ni u) a k
      · intro k;simpa only [TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right] using Ne.symm (B.da d (I u) a)
    · intro b;simpa only [A,append_reserved_owner_right] using Ne.symm (B.da e (I u) a)
  let q := (pc r).val
  let Tr := fun a : Fin (B.k (I r))=>v (C r a.succ)
  let Tk := fun a : Fin (B.k (I k))=>v (C k a.succ)
  let D := joinVectors E Tr
  let Rf' : Fin ((B.k i+1+1+B.k (I r))+1)→Fin (n+6)→R := Fin.cases q D
  have gn := physical_covering_val_nonzero_of_weight_zero (pc r) rz
  have qp : 0<dot q q := by
    have U := AwgnFieldProjection.dot_self_nonneg q
    apply Classical.byContradiction
    intro e
    obtain ⟨j,ne⟩ := gn
    exact ne (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) j)
  have nz : ∃ j,R0.val j≠0 := by
    obtain ⟨j,ne⟩ := gn
    refine ⟨j,fun e=>ne ?_⟩
    have J := congrFun opp j
    change q j=0
    change R0.val j= -(c*q j) at J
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
      (fun u=>by
        simp only [E,E₀,joinVectors,Fin.addCases_left]
        exact Fin.addCases (motive:=fun u=>dot (B.activatesOneProbes i d u) (v (C a b.succ))=0)
          (fun u=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_left]
            using B.ao i (I a) (Ne.symm (ni a)) u.succ b.succ)
          (fun _=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right,dot_comm]
            using B.ed (I a) b.succ d) u)
      (fun _=>by simpa only [E,joinVectors,Fin.addCases_right,dot_comm] using B.ed (I a) b.succ e) u
  let gi := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k i)=>⟨i,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have ep a : dot (E a) q=0 :=
    Fin.addCases (motive:=fun a=>dot (E a) q=0)
      (fun a=>by
        simp only [E,E₀,joinVectors,Fin.addCases_left]
        exact Fin.addCases (motive:=fun a=>dot (B.activatesOneProbes i d a) q=0)
          (fun a=>by simpa only [q,pc,TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using gi.2.1 a (Fin.castAdd f (I r)))
          (fun _=>by simpa only [TenthLowFamilyLabelsSixResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using guardOr.1) a)
      (fun _=>by simpa only [E,joinVectors,Fin.addCases_right] using guardOr.2) a
  have qV (u : Fin 2) (a : Fin (B.k (I u))) : dot q (v (C u a.succ))=0 := by
    rw [dot_comm]
    simpa only [q,pc,C,Fin.addCases_left] using (gg u).2.1 a (Fin.castAdd f (I r))
  have DI : CoordinateIndependent D := AwgnFieldProjection.independent_orthogonal_join _ _ ei
    (B.tail_independent (I r)) (fun u a=>EM u r a)
  have rI : CoordinateIndependent Rf' := independent_orthogonal_cons q D qp DI
    (fun u=>Fin.addCases (motive:=fun u=>dot q (D u)=0)
      (fun u=>by simpa only [D,joinVectors,Fin.addCases_left,dot_comm q] using ep u)
      (fun u=>by simpa only [D,joinVectors,Fin.addCases_right,Tr] using qV r u) u)
  have Rw u a : dot (P.W0 u) (Rf' a)=0 :=
    Fin.cases (motive:=fun a=>dot (P.W0 u) (Rf' a)=0) ((pc r).Wval u)
      (fun a=>Fin.addCases (motive:=fun a=>dot (P.W0 u) (D a)=0)
        (fun a=>by simp only [D,joinVectors,Fin.addCases_left]; exact ew u a)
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
  have ai0 : Function.Injective A₀ := fin_join_injective_disjoint (B.A i) (fun _ : Fin 1=>B.D d) (B.ai i)
    (fun _ _ _=>Subsingleton.elim _ _) (fun a _=>Ne.symm (B.da d i a))
  have sepD a : A₀ a≠B.D e := Fin.addCases (motive:=fun a=>A₀ a≠B.D e)
    (fun a=>by simpa only [A₀,TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_left] using Ne.symm (B.da e i a))
    (fun _=>by simpa only [A₀,TenthLowFamilyLabelsSixResidual.activatesOneSites,Fin.addCases_right] using (fun e'=>ed (B.di e').symm)) a
  have ai : Function.Injective A := append_reserved_owner_injective _ _ ai0 sepD
  obtain ⟨RR⟩ := (P.cov (I r)).centered P.WL P.frame (B.am (I r)) rz (B.lp (I r)) (B.lm (I r)) (B.lz (I r))
    (fun u=>P.iv _ (B.am (I r) u))
  let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
  obtain ⟨ψ,ps,θ,θp,θm,ed⟩ := prepared_and_centered_opposed_closed_six (fun _ : Fin 1=>B.k (I k))
    P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G K0 sp P.frame A ms ai 0 E act
    (C r) (B.am (I r)) (B.ai (I r)) (fun a b=>Ne.symm (disA r b a)) v (pc r) rz RR σ ss κ
    (fun t=>compact_weight_positive _ _) Q (wz ▸ R0.limW) R0.val c cp opp nz rI
    (fun _=>C k) (fun _=>B.am (I k)) (fun _ a=>disA k a) (fun _ a=>B.dis (I k) (I r) (fun e=>rk (ii e.symm)) a)
    (fun a b ne=>(ne (Subsingleton.elim _ _)).elim)
    ω (fun _=>B.az (I k)) (fun _=>B.l (I k)) (fun _=>B.lp (I k)) (fun _=>B.lz (I k))
    (fun _=>pc k) B.F B.fm fs (fun u=>B.fa u (I r)) (fun u _=>B.fa u (I k))
    span R0.limV R0.global rel P.iw P.iv (fun _=>zero) finite
  let M : Fin ((((B.k i+1)+1)+1)+(B.k (I r)+1))→CentroidBlock m := Fin.addCases A (C r)
  have mg u : good (M u) := Fin.addCases (motive:=fun u=>good (M u)) (fun u=>by simpa only [M,Fin.addCases_left] using ms u) (fun u=>by simpa only [M,Fin.addCases_right] using B.am (I r) u) u
  have disM u a : M u≠C k a := Fin.addCases (motive:=fun u=>M u≠C k a)
    (fun u=>by simpa only [M,Fin.addCases_left] using Ne.symm (disA k a u))
    (fun u=>by simpa only [M,Fin.addCases_right] using B.dis (I r) (I k) (fun e=>rk (ii e)) u a) u
  have fM u a : M u≠B.F a := Fin.addCases (motive:=fun u=>M u≠B.F a)
    (fun u=>by simpa only [M,Fin.addCases_left] using Ne.symm (fs a u))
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
