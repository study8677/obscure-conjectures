import AWGNIndependentFamiliesAroundTail
import AWGNFourteenthOpposedTwoGuardThreeSpace
import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNHistoricalCenteredGuardFamilyStageSeven
import AWGNOneMacroHistorySolveSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 23000000 in
theorem RankThreeOpposedTwoGuardPacketSeven.opposed_two_guard_both_macros_terminal {m n f h c b : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacketSeven H (fun _=>k)) (ki : k≠i) (kj : k≠j)
    (rank : (B.k i+B.k j)+B.k k=3) (hb : c+b=2)
    (qd : ∀ a,dot (P.cov j).pk.val (v (B.D a))=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (xz : R0.Ω=0) (pz : (P.cov k).pk.weight=0)
    (I : Fin c→Fin B.b) (Ii : Function.Injective I)
    (S : Fin b→Fin B.b) (Si : Function.Injective S) (sep : ∀ a d,I a≠S d)
    (r : R) (rp : 0<r) (u : Fin c→R) (up : ∀ a,0<u a)
    (bal : R0.x=(fun a=> -(r*(P.cov k).pk.val a+coordinates (fun d=>v (B.D (I d))) u a)))
    (bas : CoordinateIndependent (Fin.cases (P.cov k).pk.val (fun a=>v (B.D (I a)))))
    (fy : ∀ a,dot (P.cov k).pk.val (y a)=0)
    (gy : ∀ d a,dot (v (B.D (I d))) (y a)=0)
    (pg : ∀ d,dot (P.cov k).pk.val (v (B.D (S d)))=0)
    (gg : ∀ a d,dot (v (B.D (I a))) (v (B.D (S d)))=0) :
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  let A := B.opposedSites i j
  let E := B.opposedProbes i j (P.cov j).pk.val
  let T := fun b : Fin (B.k k)=>v (B.A k b.succ)
  let D := fun a=>v (B.D (I a))
  let p := (P.cov k).pk
  let L := H.stageAfter sp 0
  let τ := fun t=>R0.σ t+H.J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
  have da d a : B.D d≠A a := Fin.addCases (motive:=fun a=>B.D d≠A a)
    (fun a=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.da d i a)
    (fun a=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.da d j a) a
  have ka a b : B.A k a≠A b := Fin.addCases (motive:=fun b=>B.A k a≠A b)
    (fun b=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_left] using B.dis k i ki a b)
    (fun b=>by simpa only [A,FourteenthLowFamilyLabelsSevenResidual.opposedSites,Fin.addCases_right] using B.dis k j kj a b) b
  let X : HistoricalCompactOn L P.W0 ω v R0.σ :=
    ⟨R0.Ω,R0.x,R0.head,R0.wL,R0.xL,R0.xG,R0.mass,R0.xW,R0.xE,
      (fun d dm ne dz=>by
        -- The compact packet stores polar inequalities for the designated guards.
        let z := fun t=>coordinates (fun b=>Z (τ t) (A b)) (H.α (R0.σ t))
        let res := fun t=>orthogonalResidual (fun b=>P.W (τ t) (R0.head.p b)) (R0.head.hp t) (z t)
        let w := fun t=>compactSiteWeight (fun _ : Fin 1=>res t) 0
        let g := fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) d) 0
        have rel := R0.head.external_relative d dm ne
        have pol := normalized_relative_pair_score_nonpositive _ res (fun t=>Z (τ t) d) w g K R0.Ω 0
          R0.x (v d) rel (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
          R0.wL (limit_along_strict_steps _ _ (dz ▸ P.iw d dm) τ ts)
          (by rw [AwgnFieldToolkit.mul_zero]) R0.xL
          (fun a=>limit_along_strict_steps _ _ (P.iv d dm a) τ ts)
        rw [dot_comm]; exact pol)⟩
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have w D (dg : D∈base) a : dot (P.W0 a) (v D)=0 := geo.2.1 _ dg _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) a
  have g := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o
    (fun D=>D∈base) B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun b : Fin (B.k k)=>⟨k,b.succ⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have tp b l : dot (T b) (P.cov l).pk.val=0 := by
    simpa only [T,Fin.addCases_left] using g.2.1 b (Fin.castAdd f l)
  have ty b a : dot (T b) (y a)=0 := by
    simpa only [T,Fin.addCases_right] using g.2.1 b (Fin.natAdd B.q a)
  have Et a b : dot (E a) (T b)=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (T b)=0) ((dot_comm _ _).trans (tp b j))
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (T b)=0)
        (fun a=>by simpa only [E,T,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao i k (Ne.symm ki) a.succ b.succ)
        (fun a=>by simpa only [E,T,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao j k (Ne.symm kj) a.succ b.succ) a) a
  have Eg a d : dot (E a) (D d)=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (D d)=0) (qd (I d))
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (D d)=0)
        (fun a=>by simpa only [E,D,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ (I d))
        (fun a=>by simpa only [E,D,FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ (I d)) a) a
  let ET := joinVectors E T
  have eti : CoordinateIndependent ET := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd (B.tail_independent k) Et
  have etp a : dot (ET a) p.val=0 := Fin.addCases (motive:=fun a=>dot (ET a) p.val=0)
    (fun a=>by simpa only [ET,joinVectors,Fin.addCases_left,p] using H.pOther a k ki kj)
    (fun a=>by simpa only [ET,joinVectors,Fin.addCases_right,p] using tp a k) a
  have etd a d : dot (ET a) (D d)=0 := Fin.addCases (motive:=fun a=>dot (ET a) (D d)=0)
    (fun a=>by simpa only [ET,joinVectors,Fin.addCases_left] using Eg a d)
    (fun a=>by simpa only [ET,joinVectors,Fin.addCases_right,T,D] using B.ed k a.succ (I d)) a
  have etw a b : dot (P.W0 a) (ET b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (ET b)=0)
    (fun b=>by simpa only [ET,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun b=>by simpa only [ET,joinVectors,Fin.addCases_right,T] using w _ (B.am k b.succ) a) b
  have ety a b : dot (ET a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (ET a) (y b)=0)
    (fun a=>by simpa only [ET,joinVectors,Fin.addCases_left] using H.pY a b)
    (fun a=>by simpa only [ET,joinVectors,Fin.addCases_right] using ty a b) a
  let J := joinVectors (Fin.cases p.val ET) D
  have Ji : CoordinateIndependent J := by
    -- Reference-row permutation moves the guards before the four old probes.
    exact independent_families_around_tail p.val D ET bas eti
      (fun b=>(dot_comm _ _).trans (etp b)) (fun d b=>(dot_comm _ _).trans (etd b d))
  have Jw a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun b=>Fin.cases (motive:=fun b=>dot (P.W0 a) (J (Fin.castAdd c b))=0)
      (by simpa only [J,joinVectors,Fin.addCases_left,Fin.cases_zero] using p.Wval a)
      (fun b=>by simpa only [J,joinVectors,Fin.addCases_left,Fin.cases_succ] using etw a b) b)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_right,D] using w _ (B.dm (I b)) a) b
  have Jy a b : dot (J a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
    (fun a=>Fin.cases (motive:=fun a=>dot (J (Fin.castAdd c a)) (y b)=0)
      (by simpa only [J,joinVectors,Fin.addCases_left,Fin.cases_zero,p] using fy b)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left,Fin.cases_succ] using ety a b) a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right,D] using gy a b) a
  have xn : ∃ a,R0.x a≠0 := by
    apply Classical.byContradiction
    intro no
    have e : R0.x=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun h=>no ⟨a,h⟩))
    have m := R0.mass
    rw [xz,e] at m
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at m
    grind only
  obtain ⟨rates⟩ := (P.cov k).centered P.WL P.frame (B.am k) pz (B.lp k) (B.lm k) (B.lz k)
    (fun a l=>P.iv _ (B.am k a) l)
  let C' := fun a=>B.D (I a)
  let D' := fun a=>B.D (S a)
  obtain ⟨stage⟩ := historical_centered_head_guard_family_calibrated_stage_seven L R0.σ R0.ss X p rates
    Fin.succ (fun _=>rfl) H.mem (B.am k) H.inj (B.ai k) (fun a b=>Ne.symm (ka b a))
    C' (fun a=>B.dm (I a)) (fun a=>B.dz (I a)) (fun a b=>da (I a) b) (fun a b=>B.da (I a) k b)
    (fun _ _ e=>Ii (B.di e)) 0 0 K0 sp P.WL P.iw P.iv r u rp up xz pz bal xn Ji Jw
  let M := entryJoin3 A (B.A k) C'
  have mI : Function.Injective M := fin_join_injective_disjoint _ _
    (fin_join_injective_disjoint _ _ H.inj (B.ai k) (fun a b=>Ne.symm (ka b a)))
    (fun _ _ e=>Ii (B.di e))
    (fun a d=>Fin.addCases (motive:=fun a=>Fin.addCases A (B.A k) a≠C' d)
      (fun a=>by simpa only [Fin.addCases_left,C'] using Ne.symm (da (I d) a)) (fun a=>by simpa only [Fin.addCases_right,C'] using Ne.symm (B.da (I d) k a)) a)
  have mg a : M a∈base := Fin.addCases (motive:=fun a=>M a∈base)
    (fun a=>Fin.addCases (motive:=fun a=>M (Fin.castAdd c a)∈base)
      (fun u=>by simpa only [M,entryJoin3_left] using H.mem u)
      (fun u=>by simpa only [M,entryJoin3_middle] using B.am k u) a)
    (fun a=>by simpa only [M,entryJoin3_right,C'] using B.dm (I a)) a
  have mf a b : B.F a≠M b := Fin.addCases (motive:=fun b=>B.F a≠M b)
    (fun b=>Fin.addCases (motive:=fun b=>B.F a≠M (Fin.castAdd c b))
      (fun u=>by simpa only [M,entryJoin3_left] using H.fdis a u)
      (fun u=>by simpa only [M,entryJoin3_middle] using B.fa a k u) b)
    (fun b=>by simpa only [M,entryJoin3_right,C'] using Ne.symm (B.df (I b) a)) b
  have md d b : D' d≠M b := Fin.addCases (motive:=fun b=>D' d≠M b)
    (fun b=>Fin.addCases (motive:=fun b=>D' d≠M (Fin.castAdd c b))
      (fun u=>by simpa only [M,entryJoin3_left,D'] using da (S d) u)
      (fun u=>by simpa only [M,entryJoin3_middle,D'] using B.da (S d) k u) b)
    (fun b=>by
      simp only [M,entryJoin3_right,D',C']
      exact fun e=>sep b d (B.di e.symm)) b
  have eg a d : dot (E a) (v (D' d))=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (v (D' d))=0) (qd (S d))
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v (D' d))=0)
        (fun a=>by simpa only [E,D',FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ (S d))
        (fun a=>by simpa only [E,D',FourteenthLowFamilyLabelsSevenResidual.opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ (S d)) a) a
  have etg a d : dot (ET a) (v (D' d))=0 := Fin.addCases (motive:=fun a=>dot (ET a) (v (D' d))=0)
    (fun a=>by simpa only [ET,joinVectors,Fin.addCases_left] using eg a d)
    (fun a=>by simpa only [ET,joinVectors,Fin.addCases_right,T,D'] using B.ed k a.succ (S d)) a
  have Jg a d : dot (J a) (v (D' d))=0 := Fin.addCases (motive:=fun a=>dot (J a) (v (D' d))=0)
    (fun a=>Fin.cases (motive:=fun a=>dot (J (Fin.castAdd c a)) (v (D' d))=0)
      (by simpa only [J,joinVectors,Fin.addCases_left,Fin.cases_zero,p,D'] using pg d)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left,Fin.cases_succ] using etg a d) a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right,D,D'] using gg a d) a
  let state : OneMacroHistoryStateSevenResidual base P.W P.W0 Z P.o s K P.H P.Q P.S P.G P.frame ω v B.F y 0 b :=
    ⟨_,_,by omega,M,J,D',(by omega),mg,mI,mf,(fun a=>B.dm (S a)),(fun _ _ e=>Si (B.di e)),md,
      (fun a f=>B.df (S a) f),(fun a=>B.dz (S a)),Ji,Jw,Jg,Jy,
      independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd S (fun _ _ e=>Si e),
      (fun a b ne=>B.doff (S a) (S b) (fun e=>ne (Si e))),stage⟩
  simpa only [show (1+f)-0=f+1 by omega] using OneMacroHistoryStateSevenResidual.solve P.WL P.iv P.iw K0 sp B.fm yl b state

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
