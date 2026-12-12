import AWGNSimplexFamilyMergedTargetEdgesFiveSixResidual
import AWGNAnyOrthogonalThreeFamilyFullSpanSix
import AWGNStableGroupWitnessFromHead
import AWGNFourteenthTwoGuardPredicates
import AWGNPreparedSingleMergeNoGuardsSevenResidual
import AWGNTenthAfterLowOpposedMacrosClosed
import AWGNDualSimplexGuardFamilyPhysicalCalibrated
import AWGNOneMacroHistorySolveSevenResidual
import AWGNNestedSharpFromActualRate
import AWGNIndependentThreeBeforeTails

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 48000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.height_eight_rank_two_two_macros_guard_family_terminal {m n f h c e : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j : Fin B.q) (ij : i≠j)
    (rk : B.k i+B.k j=2) (dim : c+e=4)
    (d : Fin c→Fin B.b) (di : Function.Injective d)
    (l : Fin e→Fin B.b) (li : Function.Injective l) (dl : ∀ k j,d k≠l j)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (u : Fin c→R) (rp : 0<r) (up : ∀ k,0<u k)
    (rel : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a+coordinates (fun k=>v (B.D (d k))) u a=0)
    (VI : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun k=>v (B.D (d k)))))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (jy : ∀ k,dot (P.cov j).pk.val (y k)=0)
    (dy : ∀ k f,dot (v (B.D (d k))) (y f)=0)
    (jd : ∀ k,dot (P.cov j).pk.val (v (B.D (l k)))=0)
    (dd : ∀ k j,dot (v (B.D (d k))) (v (B.D (l j)))=0) :
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  let p := fun l=>(P.cov l).pk
  let X := B.A i
  let Y := B.A j
  let D := fun k=>B.D (d k)
  let good := fun D=>D∈base
  let a := B.k i+B.k j
  let tails : Fin a→Fin (n+7)→R := joinVectors (fun u : Fin (B.k i)=>v (X u.succ)) (fun u : Fin (B.k j)=>v (Y u.succ))
  let pick : Fin a→Sigma (fun u : Fin B.q=>Fin (B.k u+1)) := Fin.addCases
    (motive:=fun _=>Sigma (fun u : Fin B.q=>Fin (B.k u+1))) (fun u=>⟨i,u.succ⟩) (fun u=>⟨j,u.succ⟩)
  let H : Fin ((c+a)+1)→Fin (n+7)→R := Fin.cases (p j).val (joinVectors (fun k=>v (D k)) tails)
  have geom := simplex_family_compact_pair_geometry (fun l=>B.k l+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz pick id
    (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
  have matchT l : tails l=v (B.A (pick l).1 (pick l).2) := by
    refine Fin.addCases (motive:=fun l=>tails l=v (B.A (pick l).1 (pick l).2)) ?_ ?_ l
    · intro u
      rw [show pick (Fin.castAdd (B.k j) u)=⟨i,u.succ⟩ from Fin.addCases_left u]
      simp only [tails,joinVectors,Fin.addCases_left,X]
    · intro u
      rw [show pick (Fin.natAdd (B.k i) u)=⟨j,u.succ⟩ from Fin.addCases_right u]
      simp only [tails,joinVectors,Fin.addCases_right,Y]
  let V : Fin (c+1)→Fin (n+7)→R := Fin.cases (p j).val (fun k=>v (D k))
  let L := joinVectors V tails
  have Li : CoordinateIndependent L :=
    AwgnFieldProjection.independent_orthogonal_join _ _ VI
      (AwgnFieldProjection.independent_orthogonal_join _ _ (B.tail_independent i) (B.tail_independent j)
        (fun a b=>B.ao i j ij a.succ b.succ))
      (fun k l=>Fin.cases (motive:=fun k=>dot (V k) (tails l)=0)
        (by rw [dot_comm,matchT];simpa only [Fin.addCases_left,V,Fin.cases_zero] using geom.2.1 l (Fin.castAdd f j))
        (fun u=>by rw [dot_comm,matchT];simpa only [V,Fin.cases_succ,D] using B.ed (pick l).1 (pick l).2 (d u)) k)
  have sz : (c+a)+1=c+1+a := by omega
  have HI : CoordinateIndependent H := by
    have E : (fun k=>L (Fin.cast sz k))=H := by
      funext k
      refine Fin.cases (motive:=fun k=>L (Fin.cast sz k)=H k) ?_ ?_ k
      · rw [show Fin.cast sz (0:Fin ((c+a)+1))=Fin.castAdd a (0:Fin (c+1)) from Fin.ext rfl]
        simp only [L,joinVectors,Fin.addCases_left]
        rfl
      · intro k
        refine Fin.addCases (motive:=fun k=>L (Fin.cast sz k.succ)=H k.succ) ?_ ?_ k
        · intro j
          rw [show Fin.cast sz (Fin.castAdd a j).succ=Fin.castAdd a j.succ from Fin.ext rfl]
          simp only [L,H,joinVectors,Fin.addCases_left,Fin.cases_succ,V]
        · intro j
          rw [show Fin.cast sz (Fin.natAdd c j).succ=Fin.natAdd (c+1) j from Fin.ext (by simp;omega)]
          simp only [L,H,joinVectors,Fin.addCases_right,Fin.cases_succ]
    exact E ▸ independent_rows_cast sz L Li
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have wn C (cm : C∈base) l : dot (P.W0 l) (v C)=0 := geo.2.1 _ cm _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ cm) l
  have HW l k : dot (P.W0 l) (H k)=0 :=
    Fin.cases (motive:=fun k=>dot (P.W0 l) (H k)=0) ((p j).Wval l)
      (fun k=>Fin.addCases (motive:=fun k=>dot (P.W0 l) (H k.succ)=0)
        (fun j=>by simpa only [H,Fin.cases_succ,joinVectors,Fin.addCases_left] using wn (D j) (B.dm (d j)) l)
        (fun j=>by simpa only [H,Fin.cases_succ,joinVectors,Fin.addCases_right,matchT] using
          (wn _ (B.am (pick j).1 (pick j).2) l)) k) k
  let g := fun t d=>compactSiteWeight (fun _ : Fin 1=>Z t (B.D d)) 0
  have gz d : RealConverges (fun t=>g t d) 0 := B.dz d ▸ P.iw _ (B.dm d)
  obtain ⟨RA⟩ := (P.cov i).centered P.WL P.frame (B.am i) iz (B.lp i) (B.lm i) (B.lz i) (fun l=>P.iv _ (B.am i l))
  obtain ⟨RB⟩ := (P.cov j).centered P.WL P.frame (B.am j) jz (B.lp j) (B.lm j) (B.lz j) (fun l=>P.iv _ (B.am j l))
  have Di : Function.Injective D := fun _ _ h=>di (B.di h)
  obtain ⟨J,α,αp,αm,αrate,αprobe,gg,cal,gp,van,room,cRoom,cL⟩ := dual_simplex_guard_family_physical_calibrated P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G
    K0 P.frame sp X Y D (B.am i) (B.am j) (fun k=>B.dm (d k)) (B.ai i) (B.ai j) Di
    (B.dis j i (Ne.symm ij)) (fun k=>B.da (d k) i) (fun k=>B.da (d k) j)
    v (p i) (p j) RA RB iz jz r u rp up rel HI (fun k=>gz (d k)) (fun k=>P.iv _ (B.dm (d k)))
  let M := entryJoin3 X Y D
  have XYi : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) X Y) :=
    fin_join_injective_disjoint X Y (B.ai i) (B.ai j) (B.dis i j ij)
  have guardsVs (a : Fin B.b) l : Fin.addCases (motive:=fun _=>CentroidBlock m) X Y l≠B.D a :=
    Fin.addCases (motive:=fun l=>Fin.addCases (motive:=fun _=>CentroidBlock m) X Y l≠B.D a)
      (fun u=>by simpa only [Fin.addCases_left] using Ne.symm (B.da a i u))
      (fun u=>by simpa only [Fin.addCases_right] using Ne.symm (B.da a j u)) l
  have Mi : Function.Injective M := fin_join_injective_disjoint _ _ XYi Di (fun l z=>guardsVs (d z) l)
  have Mm z : M z∈base := by
    refine Fin.addCases (motive:=fun z=>M z∈base) ?_ ?_ z
    · intro z
      refine Fin.addCases (motive:=fun z=>M (Fin.castAdd c z)∈base) ?_ ?_ z
      · intro z;simpa only [M,entryJoin3_left] using B.am i z
      · intro z;simpa only [M,entryJoin3_middle] using B.am j z
    · intro z;simpa only [M,entryJoin3_right] using B.dm (d z)
  have Fd l z : B.F l≠M z := by
    refine Fin.addCases (motive:=fun z=>B.F l≠M z) ?_ ?_ z
    · intro z
      refine Fin.addCases (motive:=fun z=>B.F l≠M (Fin.castAdd c z)) ?_ ?_ z
      · intro z;simpa only [M,entryJoin3_left] using B.fa l i z
      · intro z;simpa only [M,entryJoin3_middle] using B.fa l j z
    · intro z;simpa only [M,entryJoin3_right] using Ne.symm (B.df (d z) l)
  let V' := fun k=>B.D (l k)
  have V'i : Function.Injective V' := fun _ _ h=>li (B.di h)
  have V'I : CoordinateIndependent (fun k=>v (V' k)) :=
    independent_injective_owner_subframe _ B.dd l (fun _ _ h=>li h)
  have V'd k z : V' k≠M z := by
    refine Fin.addCases (motive:=fun z=>V' k≠M z) ?_ ?_ z
    · intro z
      refine Fin.addCases (motive:=fun z=>V' k≠M (Fin.castAdd c z)) ?_ ?_ z
      · intro z;simpa only [M,entryJoin3_left] using B.da (l k) i z
      · intro z;simpa only [M,entryJoin3_middle] using B.da (l k) j z
    · intro z;simpa only [M,entryJoin3_right,D,V'] using
        (fun h=>dl z k (B.di h.symm) : B.D (l k)≠B.D (d z))
  have Hy k f : dot (H k) (y f)=0 := Fin.cases (motive:=fun k=>dot (H k) (y f)=0)
    (jy f) (fun k=>Fin.addCases (motive:=fun k=>dot (H k.succ) (y f)=0)
      (fun j=>by simpa only [H,Fin.cases_succ,joinVectors,Fin.addCases_left] using dy j f)
      (fun j=>by
        change dot (joinVectors (fun k=>v (D k)) tails (Fin.natAdd c j)) (y f)=0
        rw [show joinVectors (fun k=>v (D k)) tails (Fin.natAdd c j)=tails j from Fin.addCases_right j,matchT]
        simpa only [Fin.addCases_right] using geom.2.1 j (Fin.natAdd B.q f)) k) k
  have HV k f : dot (H k) (v (V' f))=0 := Fin.cases (motive:=fun k=>dot (H k) (v (V' f))=0)
    (jd f) (fun k=>Fin.addCases (motive:=fun k=>dot (H k.succ) (v (V' f))=0)
      (fun j=>by simpa only [H,Fin.cases_succ,joinVectors,Fin.addCases_left] using dd j f)
      (fun j=>by
        change dot (joinVectors (fun k=>v (D k)) tails (Fin.natAdd c j)) (v (V' f))=0
        rw [show joinVectors (fun k=>v (D k)) tails (Fin.natAdd c j)=tails j from Fin.addCases_right j,matchT]
        exact B.ed (pick j).1 (pick j).2 (l f)) k) k
  let τ := fun t=>t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  have hist a b (ne : a≠b) : NestedDirectedSharpGauges (fun t=>s (τ t)) (fun t=>α t a) (fun t=>α t b)
      (fun t=>K-dot (Z (τ t) (M a)) (Z (τ t) (M b))) := by
    apply directed_sharp_gauges_of_exact_rate _ _ _ _ (fun t=>sp (τ t)) (fun t=>αp t a) (fun t=>αp t b)
    simpa only [zeroSelfDeficit,ne,ite_false,τ,M] using αrate a b
  let step : ActivatedSimplexGuards P.W Z P.o good s K P.H P.Q P.S P.G P.frame M H :=
    ⟨τ,ts,α,αp,αm,αrate,αprobe,gg,gp,van,room,(fun a b ne=>Or.inr (hist a b ne)),cal,cL,cRoom⟩
  have Dm : ((c+a)+1)+0+e=7 := by dsimp [a];omega
  let state : OneMacroHistoryStateSevenResidual base P.W P.W0 Z P.o s K P.H P.Q P.S P.G P.frame ω v B.F y 0 e :=
    ⟨_,(c+a)+1,Dm,M,H,V',(by omega),Mm,Mi,Fd,(fun k=>B.dm (l k)),V'i,V'd,(fun k=>B.df (l k)),
      (fun k=>B.dz (l k)),HI,HW,HV,Hy,V'I,(fun k j ne=>B.doff (l k) (l j) (fun h=>ne (li h))),step⟩
  simpa only [show (1+f)-0=f+1 by omega] using OneMacroHistoryStateSevenResidual.solve P.WL P.iv P.iw K0 sp B.fm yl e state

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
