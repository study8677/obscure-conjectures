import AWGNFourteenthBothGuardsSecondaryPlane
import AWGNHistoryRetainedGuardPlaneClosedOfCross
import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNFourteenthGuardTriangleHistoricalCross
import AWGNFourteenthLoneGuardTriangleClosed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)

set_option maxHeartbeats 26000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_pure_opposed_lone_guard {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (rank : (B.k i+B.k j)+B.k k=4) (d : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0) (r : R) (rp : 0<r)
    (opp : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a=0)
    (qg : dot (P.cov j).pk.val (v (B.D d))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+1)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  obtain ⟨H⟩ := B.pair_opposed_initial_blend i j ij P iz jz r rp opp K0 sp y yl
  let A := B.opposedSites i j
  let q := (P.cov j).pk.val
  let E := B.opposedProbes i j q
  let T := fun a : Fin (B.k k)=>v (B.A k a.succ)
  let p := (P.cov k).pk
  let D := B.D d
  let st := H.stageAfter sp 0
  have ar : (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1 := by omega
  let A' := fun u : Fin ((B.k i+B.k j+1)+1)=>A (Fin.cast ar.symm u)
  let act := st.castSites ar
  have ag : ∀ a,A' a∈base := fun a=>H.mem _
  have ai : Function.Injective A' := fun _ _ e=>Fin.ext (congrArg (fun z : Fin ((B.k i+1)+(B.k j+1))=>z.val) (H.inj e))
  have sep X (xi : ∀ a,X≠B.A i a) (xj : ∀ a,X≠B.A j a) b : X≠A b :=
    Fin.addCases (motive:=fun b=>X≠A b)
      (fun b=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using xi b)
      (fun b=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using xj b) b
  have ka a b : B.A k a≠A' b := sep _ (B.dis k i (Ne.symm ik) a) (B.dis k j (Ne.symm jk) a) _
  have da b : D≠A' b := sep _ (B.da d i) (B.da d j) _
  have fa a b : B.F a≠A' b := H.fdis a _
  have dg : ∃ a,v D a≠0 := by
    apply Classical.byContradiction
    intro no
    have z : v D=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun e=>no ⟨a,e⟩))
    have ind : CoordinateIndependent (fun _ : Fin 1=>v D) :=
      independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd (fun _=>d) (fun _ _ _=>Subsingleton.elim _ _)
    rw [z] at ind
    have C := ind (fun _=>1) (fun j=>by simp only [AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]) 0
    grind only
  have geo := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k k)=>⟨k,a.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun u=>(P.cov u).pk) y yl P.iw P.iv
  have tp a : dot (T a) p.val=0 := by simpa only [T,p,Fin.addCases_left] using geo.2.1 a (Fin.castAdd f k)
  have ty a b : dot (T a) (y b)=0 := by simpa only [T,Fin.addCases_right] using geo.2.1 a (Fin.natAdd B.q b)
  have tq a : dot (T a) q=0 := by simpa only [T,q,Fin.addCases_left] using geo.2.1 a (Fin.castAdd f j)
  have tw a b : dot (P.W0 a) (T b)=0 := (physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    s K P.H P.Q P.S P.G P.frame).2.1 _ (B.am k b.succ) _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am k b.succ)) a
  have et a b : dot (E a) (T b)=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (T b)=0) ((dot_comm _ _).trans (tq b))
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (T b)=0)
        (fun a=>by simpa only [E,T,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao i k ik a.succ b.succ)
        (fun a=>by simpa only [E,T,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao j k jk a.succ b.succ) a) a
  have eg a : dot (E a) (v D)=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (v D)=0) qg
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v D)=0)
        (fun a=>by simpa only [E,D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
        (fun a=>by simpa only [E,D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d) a) a
  refine history_retained_guard_plane_closed_of_cross act p
    (fun z=>(P.cov k).centered P.WL P.frame (B.am k) z (B.lp k) (B.lm k) (B.lz k) (fun a b=>P.iv _ (B.am k a) b))
    ag ai (B.am k) (B.ai k) ka (B.az k) (B.l k) (B.lp k) (B.lz k) D (B.dm d) (B.dz d) da (B.da d k) dg
    B.F B.fm B.fi fa (fun a b=>B.fa a k b) (B.df d) y yl (by omega) K0 sp P.WL P.iw P.iv
    H.pInd (B.tail_independent k) H.pW tw et (fun a=>H.pOther a k (Ne.symm ik) (Ne.symm jk)) tp eg
    (fun a=>B.ed k a.succ d) H.pY ty ?_
  intro stage δ X ds
  let τ := fun t=>stage.σ (δ t)
  have ts : AwgnBisection.StrictSteps τ := strict_steps_compose_sequences stage.σ δ stage.ss ds
  have apart l (lk : l≠k) a b : B.A l a≠appendReservedOwner (B.A k) D b :=
    Fin.addCases (motive:=fun b=>B.A l a≠appendReservedOwner (B.A k) D b)
      (fun b=>by simpa only [append_reserved_owner_left] using B.dis l k lk a b)
      (fun _=>by simpa only [D,append_reserved_owner_right] using Ne.symm (B.da d l a)) b
  have bal : (P.cov i).pk.val=(fun a=> -(r*q a)) := funext (fun a=>awgn_add_eq_zero_negative _ _ (opp a))
  have ket : q=(fun a=> -((1:R)*(-q a))) := by funext a;grind only
  let Si := HistoricalGuardSponsor.ofCover (P.cov i).pk (B.am i) sp q r rp iz bal
  let Sj := HistoricalGuardSponsor.ofCover (P.cov j).pk (B.am j) sp (fun a=>-q a) 1 (by grind only) jz ket
  have q0 := X.noReturnFromSponsor sp q (Si.along τ ts) (apart i ik)
    (X.polarOfDisjointCompactSponsor sp q (Sj.along τ ts) (apart j jk))
  have ai' := X.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) (apart i ik) (B.l i) (B.lp i) (B.lz i)
  have aj' := X.orthogonalPositiveCore (B.A j) (B.am j) (B.az j) (apart j jk) (B.l j) (B.lp j) (B.lz j)
  intro a
  exact Fin.cases (motive:=fun a=>dot (E a) X.val=0) q0
    (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) X.val=0)
      (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using ai' a.succ)
      (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using aj' a.succ) a) a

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
