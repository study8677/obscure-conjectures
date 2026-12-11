import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNFourteenthRankFourOpposedFamilyPacket
import AWGNHistoricalCenteredGuardFamilyStageSeven
import AWGNHistoryOneRetainedFinalLineSeven
import AWGNIndependentOrthogonalCons

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 24000000 in
theorem RankFourOpposedFamilyPacketSeven.mixed_opposed_terminal_seven {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {I : Fin 2→Fin B.q}
    (R0 : RankFourOpposedFamilyPacketSeven H I) (ii : Function.Injective I)
    (ni : ∀ k,I k≠i) (nj : ∀ k,I k≠j)
    (r k : Fin 2) (rk : r≠k) (rank : (B.k i+B.k j)+(B.k (I r)+B.k (I k))=4)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ u a,RealConverges (fun t=>Z t (B.F u) a) (y u a))
    (wz : R0.Ω=0) (rz : (P.cov (I r)).pk.weight=0)
    (c : R) (cp : 0<c) (opp : R0.x=(fun a=> -(c*(P.cov (I r)).pk.val a)))
    (qrY : ∀ u,dot (P.cov (I r)).pk.val (y u)=0)
    (qkOr : dot (P.cov (I r)).pk.val (P.cov (I k)).pk.val=0) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  let τ := fun t=>R0.σ t+H.J
  let U := fun t=>coordinates (fun a=>Z (τ t) (B.opposedSites i j a)) (H.α (R0.σ t))
  let Q := fun t=>orthogonalResidual (fun a=>P.W (τ t) (R0.head.p a)) (R0.head.hp t) (U t)
  let pc := fun u=>(P.cov (I u)).pk
  classical
  let good := fun D=>D∈base
  let A := B.opposedSites i j
  let E := B.opposedProbes i j (P.cov j).pk.val
  let C := fun u=>B.A (I u)
  let q := (pc r).val
  let Tr := fun a : Fin (B.k (I r))=>v (C r a.succ)
  let Tk := fun a : Fin (B.k (I k))=>v (C k a.succ)
  let D := joinVectors E Tr
  let Rf' : Fin (((B.k i+B.k j)+1+B.k (I r))+1)→Fin (n+7)→R := Fin.cases q D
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
  have EM u (a : Fin 2) (b : Fin (B.k (I a))) : dot (E u) (v (C a b.succ))=0 := by
    refine Fin.cases (motive:=fun u=>dot (E u) (v (C a b.succ))=0) ?_ ?_ u
    · rw [dot_comm]
      simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_zero,C,Fin.addCases_left] using (gg a).2.1 b (Fin.castAdd f j)
    · intro u
      refine Fin.addCases (motive:=fun u=>dot (E u.succ) (v (C a b.succ))=0) ?_ ?_ u
      · intro u
        simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao i (I a) (Ne.symm (ni a)) u.succ b.succ
      · intro u
        simpa only [E,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao j (I a) (Ne.symm (nj a)) u.succ b.succ
  have qV (u : Fin 2) (a : Fin (B.k (I u))) : dot q (v (C u a.succ))=0 := by
    rw [dot_comm]
    simpa only [q,pc,C,Fin.addCases_left] using (gg u).2.1 a (Fin.castAdd f (I r))
  have DI : CoordinateIndependent D := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd
    (B.tail_independent (I r)) (fun u a=>EM u r a)
  have rI : CoordinateIndependent Rf' := independent_orthogonal_cons q D qp DI
    (fun u=>Fin.addCases (motive:=fun u=>dot q (D u)=0)
      (fun u=>by simpa only [D,joinVectors,Fin.addCases_left,dot_comm q] using H.pOther u (I r) (ni r) (nj r))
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
  have dis u a b : C u a≠A b := by
    refine Fin.addCases (motive:=fun b=>C u a≠A b) ?_ ?_ b
    · intro k;simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.dis (I u) i (ni u) a k
    · intro k;simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.dis (I u) j (nj u) a k
  obtain ⟨RR⟩ := (P.cov (I r)).centered P.WL P.frame (B.am (I r)) rz (B.lp (I r)) (B.lm (I r)) (B.lz (I r))
    (fun u=>P.iv _ (B.am (I r) u))
  let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  let Lτ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H τ ts
  let L := H.stageAfter sp 0
  have pol X (hm : good X) (da : ∀ a,X≠A a) (z : ω X=0) : dot (v X) R0.x≤0 := by
    let wt := fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) X) 0
    have h := normalized_relative_pair_score_nonpositive _ Q (fun t=>Z (τ t) X) κ wt K R0.Ω 0 R0.x (v X)
      (R0.head.external_relative X hm da) (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>le_of_lt (compact_weight_positive _ _)) R0.wL
      (z ▸ Lτ _ _ (P.iw _ hm)) (by rw [AwgnFieldToolkit.mul_zero]) R0.xL (fun j=>Lτ _ _ (P.iv _ hm j))
    exact (dot_comm R0.x (v X)) ▸ h
  let PA : HistoricalCompactOn L P.W0 ω v R0.σ :=
    ⟨R0.Ω,R0.x,R0.head,R0.wL,R0.xL,R0.xG,R0.mass,R0.xW,R0.xE,pol⟩
  let empty : Fin 0→CentroidBlock m := fun i=>Fin.elim0 i
  let ec : Fin 0→R := fun i=>Fin.elim0 i
  let M := entryJoin3 A (C r) empty
  let PE := joinVectors Rf' (fun i=>v (empty i))
  have same (a : Fin (((B.k i+B.k j)+1+B.k (I r))+1)) : PE a=Rf' a :=
    Fin.addCases (motive:=fun a=>PE a=Rf' a) (fun _=>Fin.addCases_left _) (fun i=>Fin.elim0 i) a
  have PEI : CoordinateIndependent PE := (funext same).symm ▸ rI
  have PEW u a : dot (P.W0 u) (PE a)=0 := by rw [same]; exact Rw u a
  obtain ⟨act⟩ := historical_centered_head_guard_family_calibrated_stage_seven L R0.σ R0.ss PA (pc r) RR
    (fun a=>a.succ) (fun _=>rfl) H.mem (B.am (I r)) H.inj (B.ai (I r)) (fun a b=>Ne.symm (dis r b a))
    empty (fun a=>Fin.elim0 a) (fun a=>Fin.elim0 a) (fun a=>Fin.elim0 a) (fun a=>Fin.elim0 a)
    (fun a=>Fin.elim0 a) 0 0 K0 sp P.WL P.iw P.iv c ec cp (fun a=>Fin.elim0 a) wz rz
    (by simpa only [coordinates,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] using opp) nz PEI PEW
  have lift (z : CentroidBlock m) (dA : ∀ a,z≠A a) (dC : ∀ a,z≠C r a) u : z≠M u :=
    Fin.addCases (motive:=fun u=>z≠M u)
      (Fin.addCases (motive:=fun u=>z≠M (Fin.castAdd 0 u))
        (fun a=>by simpa only [M,entryJoin3_left] using dA a)
        (fun a=>by simpa only [M,entryJoin3_middle] using dC a))
      (fun u=>Fin.elim0 u) u
  have ma u : good (M u) := Fin.addCases (motive:=fun u=>good (M u))
    (Fin.addCases (motive:=fun u=>good (M (Fin.castAdd 0 u)))
      (fun a=>by simpa only [M,entryJoin3_left] using H.mem a)
      (fun a=>by simpa only [M,entryJoin3_middle] using B.am (I r) a))
    (fun u=>Fin.elim0 u) u
  have mi : Function.Injective M := fin_join_injective_disjoint _ _ (fin_join_injective_disjoint _ _ H.inj (B.ai (I r))
    (fun a b=>Ne.symm (dis r b a))) (fun a=>Fin.elim0 a) (fun _ a=>Fin.elim0 a)
  have ne : I r≠I k := fun e=>rk (ii e)
  have cpOr a : dot (PE a) (pc k).val=0 := by
    rw [same]
    exact Fin.cases (motive:=fun a=>dot (Rf' a) (pc k).val=0) qkOr
      (fun a=>Fin.addCases (motive:=fun a=>dot (D a) (pc k).val=0)
        (fun a=>by simpa only [D,joinVectors,Fin.addCases_left] using H.pOther a (I k) (ni k) (nj k))
        (fun a=>by simpa only [D,joinVectors,Fin.addCases_right,Tr,Fin.addCases_left,C,pc] using
          (gg r).2.1 a (Fin.castAdd f (I k))) a) a
  have pY a u : dot (PE a) (y u)=0 := by
    rw [same]
    exact Fin.cases (motive:=fun a=>dot (Rf' a) (y u)=0) (qrY u)
      (fun a=>Fin.addCases (motive:=fun a=>dot (D a) (y u)=0)
        (fun a=>by simpa only [D,joinVectors,Fin.addCases_left] using H.pY a u)
        (fun a=>by simpa only [D,joinVectors,Fin.addCases_right,Tr,Fin.addCases_right,C] using
          (gg r).2.1 a (Fin.natAdd B.q u)) a) a
  let V := joinVectors PE Tk
  have VI : CoordinateIndependent V := AwgnFieldProjection.independent_orthogonal_join _ _ PEI (B.tail_independent (I k))
    (fun a b=>by rw [same];exact Rk a b)
  have orf (x : Fin (n+7)→R) (e : ∀ a,dot (PE a) x=0) (f : ∀ a,dot (Tk a) x=0) a : dot (V a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (V a) x=0)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_left] using e a)
      (fun a=>by simpa only [V,joinVectors,Fin.addCases_right] using f a) a
  exact history_one_retained_final_line_seven P.W P.W0 P.WL Z P.o s K P.H P.Q P.S P.G K0 sp P.frame
    M ma mi PE act (C k) (B.am (I k)) (B.ai (I k)) (fun a=>lift _ (dis k a) (B.dis (I k) (I r) (Ne.symm ne) a)) ω v
    (B.az (I k)) (B.l (I k)) (B.lp (I k)) (B.lz (I k)) (pc k)
    (fun hz=>(P.cov (I k)).centered P.WL P.frame (B.am (I k)) hz (B.lp (I k)) (B.lm (I k)) (B.lz (I k))
      (fun a=>P.iv _ (B.am (I k) a))) B.F B.fm B.fi
    (fun a=>lift _ (H.fdis a) (B.fa a (I r))) (fun a=>B.fa a (I k)) y yl (by omega) VI
    (fun u a=>(dot_comm _ _).trans (orf _ (fun a=>(dot_comm _ _).trans (PEW u a))
      (fun b=>(dot_comm _ _).trans (tz u k b.succ)) a))
    (orf _ cpOr (fun a=>by simpa only [Tk,C,pc,Fin.addCases_left] using (gg k).2.1 a (Fin.castAdd f (I k))))
    (fun a u=>orf _ (fun a=>pY a u) (fun b=>by simpa only [Tk,C,Fin.addCases_right] using (gg k).2.1 b (Fin.natAdd B.q u)) a)
    P.iw P.iv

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
