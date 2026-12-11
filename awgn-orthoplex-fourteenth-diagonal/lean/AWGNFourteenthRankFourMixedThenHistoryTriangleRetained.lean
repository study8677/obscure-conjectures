import AWGNFourteenthAlignedDisjointGuardActivationSevenResidual
import AWGNOneHistoryTwoCoversTriangleRetainedSeven
import AWGNFourteenthRankFourMixedPairCoversPlane
import AWGNIndependentTwoBeforeTails

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_mixed_then_history_triangle_retained {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k l r : Fin B.q) (ki : k≠i) (li : l≠i) (ri : r≠i)
    (kl : k≠l) (rk : r≠k) (rl : r≠l) (d : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : ((B.k i+B.k k)+B.k l)+B.k r=4)
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn H.stage P.W0 ω v σ)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (opp : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0)
    (xz : X.weight=0) (kz : (P.cov k).pk.weight=0) (lz : (P.cov l).pk.weight=0)
    (c : Fin 2→R) (cp : ∀ a,0<c a)
    (dep : coordinates (Fin.cases (P.cov k).pk.val (fun _ : Fin 1=>(P.cov l).pk.val)) c=(fun a=> -(X.val a)))
    (ind : CoordinateIndependent (Fin.cases (P.cov k).pk.val (fun _ : Fin 1=>(P.cov l).pk.val)))
    (ky : ∀ a,dot (P.cov k).pk.val (y a)=0) (ly : ∀ a,dot (P.cov l).pk.val (y a)=0)
    (kr : dot (P.cov k).pk.val (P.cov r).pk.val=0)
    (lr : dot (P.cov l).pk.val (P.cov r).pk.val=0) :
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) := by
  classical
  let S (z : Fin B.q) (zi : z≠i) := Classical.choice
    (B.low_one_guard_initial_activation i z (Ne.symm zi) d P iz u up opp K0 sp y yl)
  let E := B.activatesOneProbes i d
  let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
  let V := fun a : Fin (B.k l)=>v (B.A l a.succ)
  let Rr := fun a : Fin (B.k r)=>v (B.A r a.succ)
  let T := joinVectors (joinVectors E U) V
  let C : Fin 2→Fin (n+7)→R := Fin.cases (P.cov k).pk.val (fun _ : Fin 1=>(P.cov l).pk.val)
  let N := joinVectors C T
  let G := fun (z : Fin B.q) (w : Fin (B.k z+1))=>
    simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun _ : Fin 1=>⟨z,w⟩) id (fun t=>Nat.lt_succ_self t) (fun u=>(P.cov u).pk) y yl P.iw P.iv
  have MC z a b : dot (v (B.A z a)) (P.cov b).pk.val=0 := by
    simpa only [Fin.addCases_left] using (G z a).2.1 0 (Fin.castAdd f b)
  have MY z a b : dot (v (B.A z a)) (y b)=0 := by
    simpa only [Fin.addCases_right] using (G z a).2.1 0 (Fin.natAdd B.q b)
  have phy := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have MW z a b : dot (P.W0 a) (v (B.A z b))=0 := phy.2.1 _ (B.am z b) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am z b)) a
  have bind (x : Fin (n+7)→R) (ex : ∀ a,dot (E a) x=0) (ux : ∀ a,dot (U a) x=0)
      (vx : ∀ a,dot (V a) x=0) a : dot (T a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (T a) x=0)
      (fun a=>Fin.addCases (motive:=fun a=>dot (T (Fin.castAdd (B.k l) a)) x=0)
        (fun a=>by simpa only [T,joinVectors,Fin.addCases_left] using ex a)
        (fun a=>by simpa only [T,joinVectors,Fin.addCases_left,Fin.addCases_right] using ux a) a)
      (fun a=>by simpa only [T,joinVectors,Fin.addCases_right] using vx a) a
  have Ti : CoordinateIndependent T :=
    AwgnFieldProjection.independent_orthogonal_join _ _
      (AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd (B.tail_independent k)
        (fun a b=>(S k ki).pTail a b.succ)) (B.tail_independent l)
      (fun a b=>Fin.addCases (motive:=fun a=>dot (joinVectors E U a) (V b)=0)
        (fun a=>by simpa only [joinVectors,Fin.addCases_left,V] using (S l li).pTail a b.succ)
        (fun a=>by simpa only [joinVectors,Fin.addCases_right,U,V] using B.ao k l kl a.succ b.succ) a)
  have pE a b : dot (E b) (C a)=0 := Fin.cases (motive:=fun a=>dot (E b) (C a)=0)
    ((S k ki).pJ b) (fun _=>(S l li).pJ b) a
  have pV z (a : Fin (B.k z+1)) b : dot (v (B.A z a)) (C b)=0 :=
    Fin.cases (motive:=fun b=>dot (v (B.A z a)) (C b)=0) (MC z a k) (fun _=>MC z a l) b
  have Ni : CoordinateIndependent N :=
    AwgnFieldProjection.independent_orthogonal_join _ _ ind Ti (fun a b=>(dot_comm _ _).trans
      (bind _ (pE a) (fun b=>pV k b.succ a) (fun b=>pV l b.succ a) b))
  have cpW a b : dot (P.W0 a) (C b)=0 :=
    Fin.cases (motive:=fun b=>dot (P.W0 a) (C b)=0) ((P.cov k).pk.Wval a) (fun _=>(P.cov l).pk.Wval a) b
  have TW a b : dot (P.W0 a) (T b)=0 := (dot_comm _ _).trans
    (bind _ (fun b=>(dot_comm _ _).trans (H.pW a b)) (fun b=>(dot_comm _ _).trans (MW k a b.succ))
      (fun b=>(dot_comm _ _).trans (MW l a b.succ)) b)
  have nw a b : dot (P.W0 a) (N b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (N b)=0)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_left] using cpW a b)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_right] using TW a b) b
  have mix (x : Fin (n+7)→R) (cx : ∀ a,dot (C a) x=0) (tx : ∀ a,dot (T a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (N a) x=0)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using cx a)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_right] using tx a) a
  have ny a b : dot (N a) (y b)=0 := mix _
    (fun j=>Fin.cases (motive:=fun j=>dot (C j) (y b)=0) (ky b) (fun _=>ly b) j)
    (bind _ (H.pY · b) (fun a=>MY k a.succ b) (fun a=>MY l a.succ b)) a
  have nt a b : dot (N a) (Rr b)=0 := mix _
    (fun a=>(dot_comm _ _).trans (pV r b.succ a))
    (bind _ (fun a=>(S r ri).pTail a b.succ) (fun a=>B.ao k r (Ne.symm rk) a.succ b.succ)
      (fun a=>B.ao l r (Ne.symm rl) a.succ b.succ)) a
  have np a : dot (N a) (P.cov r).pk.val=0 := mix _
    (fun a=>Fin.cases (motive:=fun a=>dot (C a) (P.cov r).pk.val=0) kr (fun _=>lr) a)
    (bind _ (S r ri).pJ (fun a=>MC k a.succ r) (fun a=>MC l a.succ r)) a
  let τ := fun t=>H.stage.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences H.stage.σ σ H.stage.ss ss
  let ps := P.rebase τ ts
  obtain ⟨rateK⟩ := (ps.cov k).centered ps.WL ps.frame (B.am k) kz (B.lp k) (B.lm k) (B.lz k)
    (fun a b=>ps.iv _ (B.am k a) b)
  obtain ⟨rateL⟩ := (ps.cov l).centered ps.WL ps.frame (B.am l) lz (B.lp l) (B.lm l) (B.lz l)
    (fun a b=>ps.iv _ (B.am l a) b)
  exact one_history_two_covers_triangle_retained_full_span H.stage σ ss X (P.cov k).pk (P.cov l).pk
    xz kz lz H.mem (B.am k) (B.am l) H.inj (B.ai k) (B.ai l)
    (fun a b=>Ne.symm ((S k ki).jdis b a)) (fun a b=>Ne.symm ((S l li).jdis b a))
    (B.dis k l kl) c cp dep (B.A r) (B.am r) (S r ri).jdis (B.dis r k rk) (B.dis r l rl)
    (B.az r) (B.l r) (B.lp r) (B.lz r) (P.cov r).pk B.F B.fm B.fi (fun a=>B.fa a r)
    H.fdis (fun a=>B.fa a k) (fun a=>B.fa a l) y yl K0 sp P.WL P.iw P.iv
    (by omega) Ni nw ny nt np (B.tail_independent r) (fun a b=>MW r a b.succ) (fun a b=>MY r a.succ b)
    (fun a=>MC r a.succ r) rateK rateL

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
