import AWGNFourteenthOneGuardTwoRetainedAtMostThree
import AWGNHistoryRetainedGuardTriangleWithRetainedCoverSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.one_guard_history_cover_guard_triangle {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (i j k : Fin B.q) (jk : j≠k) (d l : Fin B.b) (dl : d≠l)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : (B.k i+1+B.k j)+B.k k=4)
    (z : Fin B.q) (L : LowOneGuardInitialActivationSevenResidual B i z d P y)
    (jd : ∀ u l,B.A j u≠B.activatesOneSites i d l)
    (kd : ∀ u l,B.A k u≠B.activatesOneSites i d l)
    (jE : ∀ a u,dot (B.activatesOneProbes i d a) (v (B.A j u))=0)
    (kE : ∀ a u,dot (B.activatesOneProbes i d a) (v (B.A k u))=0)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L.stage P.W0 ω v σ)
    (xz : X.weight=0) (jz : (P.cov j).pk.weight=0)
    (r u : R) (rp : 0<r) (up : 0<u)
    (opp : X.val=(fun a=> -(r*(P.cov j).pk.val a+u*v (B.D l) a)))
    (bas : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D l))))
    (gk : dot (v (B.D l)) (P.cov k).pk.val=0)
    (gy : ∀ a,dot (v (B.D l)) (y a)=0)
    (jkP : dot (P.cov j).pk.val (P.cov k).pk.val=0)
    (jy : ∀ u,dot (P.cov j).pk.val (y u)=0) :
    let E := B.activatesOneProbes i d
    (∀ a,dot (E a) (P.cov j).pk.val=0) →
    (∀ a,dot (E a) (P.cov k).pk.val=0) →
    (∀ a,dot (E a) (v (B.D l))=0) →
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  intro E Ej Ek El
  let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
  let U := fun a : Fin (B.k k)=>v (B.A k a.succ)
  let H := joinVectors E T
  have HI : CoordinateIndependent H := AwgnFieldProjection.independent_orthogonal_join _ _
    L.pInd (B.tail_independent j) (fun a b=>jE a b.succ)
  let sel : Fin (B.k j+B.k k)→Sigma (fun a : Fin B.q=>Fin (B.k a+1)) :=
    Fin.addCases (motive:=fun _=>Sigma (fun a : Fin B.q=>Fin (B.k a+1)))
      (fun u=>⟨j,u.succ⟩) (fun u=>⟨k,u.succ⟩)
  have Jsel u : sel (Fin.castAdd (B.k k) u)=⟨j,u.succ⟩ := Fin.addCases_left u
  have Ksel u : sel (Fin.natAdd (B.k j) u)=⟨k,u.succ⟩ := Fin.addCases_right u
  have JA u : B.A (sel (Fin.castAdd (B.k k) u)).1 (sel (Fin.castAdd (B.k k) u)).2=B.A j u.succ := by rw [Jsel]
  have KA u : B.A (sel (Fin.natAdd (B.k j) u)).1 (sel (Fin.natAdd (B.k j) u)).2=B.A k u.succ := by rw [Ksel]
  have G := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    sel id (fun t=>Nat.lt_succ_self t) (fun l=>(P.cov l).pk) y yl P.iw P.iv
  have JT a b : dot (T a) (P.cov b).pk.val=0 := by
    simpa only [Fin.addCases_left,JA,T] using G.2.1 (Fin.castAdd (B.k k) a) (Fin.castAdd f b)
  have KT a b : dot (U a) (P.cov b).pk.val=0 := by
    simpa only [Fin.addCases_left,KA,U] using G.2.1 (Fin.natAdd (B.k j) a) (Fin.castAdd f b)
  have JY a b : dot (T a) (y b)=0 := by
    simpa only [Fin.addCases_right,JA,T] using G.2.1 (Fin.castAdd (B.k k) a) (Fin.natAdd B.q b)
  have KY a b : dot (U a) (y b)=0 := by
    simpa only [Fin.addCases_right,KA,U] using G.2.1 (Fin.natAdd (B.k j) a) (Fin.natAdd B.q b)
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have w D (dg : D∈base) a : dot (P.W0 a) (v D)=0 := geo.2.1 _ dg _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) a
  have HW a b : dot (P.W0 a) (H b)=0 :=
    Fin.addCases (motive:=fun b=>dot (P.W0 a) (H b)=0)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_left] using L.pW a b)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_right,T] using w _ (B.am j b.succ) a) b
  have HJ b : dot (H b) (P.cov j).pk.val=0 :=
    Fin.addCases (motive:=fun b=>dot (H b) (P.cov j).pk.val=0)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_left] using Ej b)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_right] using JT b j) b
  have HK b : dot (H b) (P.cov k).pk.val=0 :=
    Fin.addCases (motive:=fun b=>dot (H b) (P.cov k).pk.val=0)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_left] using Ek b)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_right] using JT b k) b
  have HY a b : dot (H a) (y b)=0 :=
    Fin.addCases (motive:=fun a=>dot (H a) (y b)=0)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_left] using L.pY a b)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_right] using JY a b) a
  have HT a b : dot (H a) (U b)=0 :=
    Fin.addCases (motive:=fun a=>dot (H a) (U b)=0)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_left,U] using kE a b.succ)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_right,T,U] using B.ao j k jk a.succ b.succ) a
  have ext a : B.D l≠B.activatesOneSites i d a :=
    Fin.addCases (motive:=fun a=>B.D l≠B.activatesOneSites i d a)
      (fun a=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.da l i a)
      (fun _=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using fun e=>dl (B.di e.symm)) a
  have Hd a : dot (H a) (v (B.D l))=0 :=
    Fin.addCases (motive:=fun a=>dot (H a) (v (B.D l))=0)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_left] using El a)
      (fun a=>by simpa only [H,T,joinVectors,Fin.addCases_right] using B.ed j a.succ l) a
  obtain ⟨rates⟩ := (P.cov j).centered P.WL P.frame (B.am j) jz (B.lp j) (B.lm j) (B.lz j)
    (fun u t=>P.iv _ (B.am j u) t)
  exact history_retained_guard_triangle_with_retained_cover_seven L.stage
    σ ss X (P.cov j).pk rates Fin.succ (fun _=>rfl) L.mem (B.am j) L.inj (B.ai j)
    (fun u d=>Ne.symm (jd d u)) 0 0 K0 sp P.WL P.iw P.iv r rp xz jz
    (B.D l) (B.dm l) ext (B.da l j) (B.dz l) u up opp bas (w _ (B.dm l)) Hd HI HW HJ
    (B.A k) (B.am k) (B.ai k) kd (B.dis k j (Ne.symm jk)) (fun a=>Ne.symm (B.da l k a))
    (B.az k) (B.l k) (B.lp k) (B.lz k) (P.cov k).pk
    (fun z=>(P.cov k).centered P.WL P.frame (B.am k) z (B.lp k) (B.lm k) (B.lz k) (fun u t=>P.iv _ (B.am k u) t))
    B.F B.fm B.fi L.fdis (fun a b=>B.fa a j b) (fun a b=>B.fa a k b) (fun a=>Ne.symm (B.df l a)) y yl jy HY gy
    rank (B.tail_independent k) (fun a b=>w _ (B.am k b.succ) a)
    (fun a=>(dot_comm _ _).trans (KT a j)) HT (fun a=>(dot_comm _ _).trans (B.ed k a.succ l)) gk jkP HK (fun a=>KT a k) KY

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
