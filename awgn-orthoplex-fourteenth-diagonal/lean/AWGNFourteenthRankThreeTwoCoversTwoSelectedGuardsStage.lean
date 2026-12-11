import AWGNFourteenthHistoryOneCoverGuardLineClosesWithLineage
import AWGNPhysicalTracePolarOfSponsor
import AWGNFourteenthBothGuardsSecondaryPlane
import AWGNFourteenthHistoryCoversFullSpan
import AWGNHistoryOneRetainedArbitraryHeadFinalLineSeven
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
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_two_covers_two_selected_guards_stage {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j : Fin B.q) (ij : i≠j)
    (Gd : Fin 2→Fin B.b) (Gi : Function.Injective Gd)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (u : Fin 2→R) (rp : 0<r) (up : ∀ k,0<u k)
    (rel : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a+coordinates (fun k=>v (B.D (Gd k))) u a=0)
    (VI : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun k=>v (B.D (Gd k)))))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (jy : ∀ k,dot (P.cov j).pk.val (y k)=0)
    (dy : ∀ k f,dot (v (B.D (Gd k))) (y f)=0)
    : let M := entryJoin3 (B.A i) (B.A j) (fun a=>B.D (Gd a))
      let E : Fin ((2+(B.k i+B.k j))+1)→Fin (n+7)→R :=
        Fin.cases (P.cov j).pk.val (joinVectors (fun a=>v (B.D (Gd a)))
          (joinVectors (fun a : Fin (B.k i)=>v (B.A i a.succ)) (fun a : Fin (B.k j)=>v (B.A j a.succ))))
      CoordinateIndependent E ∧ (∀ a b,dot (P.W0 a) (E b)=0) ∧ (∀ a b,dot (E a) (y b)=0) ∧
      (∀ a,M a∈base) ∧ Function.Injective M ∧ (∀ a b,B.F a≠M b) ∧
      (∀ z : Fin (n+7)→R,
        dot (P.cov j).pk.val z=0 → (∀ a,dot (v (B.D (Gd a))) z=0) →
        (∀ a : Fin (B.k i),dot (v (B.A i a.succ)) z=0) →
        (∀ a : Fin (B.k j),dot (v (B.A j a.succ)) z=0) → ∀ a,dot (E a) z=0) ∧
      ∃ L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M E,
        ∃ J : Nat,∀ t,L.σ t=t+J := by
  intro M₀ E₀
  classical
  let p := fun l=>(P.cov l).pk
  let X := B.A i
  let Y := B.A j
  let D c := B.D (Gd c)
  let good := fun D=>D∈base
  let a := B.k i+B.k j
  let tails : Fin a→Fin (n+7)→R := joinVectors (fun u : Fin (B.k i)=>v (X u.succ)) (fun u : Fin (B.k j)=>v (Y u.succ))
  let pick : Fin a→Sigma (fun u : Fin B.q=>Fin (B.k u+1)) := Fin.addCases
    (motive:=fun _=>Sigma (fun u : Fin B.q=>Fin (B.k u+1))) (fun u=>⟨i,u.succ⟩) (fun u=>⟨j,u.succ⟩)
  let H : Fin ((2+a)+1)→Fin (n+7)→R := Fin.cases (p j).val (joinVectors (fun k=>v (D k)) tails)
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
  let V : Fin (2+1)→Fin (n+7)→R := Fin.cases (p j).val (fun k=>v (D k))
  let L := joinVectors V tails
  have Li : CoordinateIndependent L :=
    AwgnFieldProjection.independent_orthogonal_join _ _ VI
      (AwgnFieldProjection.independent_orthogonal_join _ _ (B.tail_independent i) (B.tail_independent j)
        (fun a b=>B.ao i j ij a.succ b.succ))
      (fun k l=>Fin.cases (motive:=fun k=>dot (V k) (tails l)=0)
        (by rw [dot_comm,matchT];simpa only [Fin.addCases_left,V,Fin.cases_zero] using geom.2.1 l (Fin.castAdd f j))
        (fun u=>by rw [dot_comm,matchT];simpa only [V,Fin.cases_succ,D] using B.ed (pick l).1 (pick l).2 (Gd u)) k)
  have sz : (2+a)+1=2+1+a := by omega
  have HI : CoordinateIndependent H := by
    have E : (fun k=>L (Fin.cast sz k))=H := by
      funext k
      refine Fin.cases (motive:=fun k=>L (Fin.cast sz k)=H k) ?_ ?_ k
      · rw [show Fin.cast sz (0:Fin ((2+a)+1))=Fin.castAdd a (0:Fin (2+1)) from Fin.ext rfl]
        simp only [L,joinVectors,Fin.addCases_left]
        rfl
      · intro k
        refine Fin.addCases (motive:=fun k=>L (Fin.cast sz k.succ)=H k.succ) ?_ ?_ k
        · intro j
          rw [show Fin.cast sz (Fin.castAdd a j).succ=Fin.castAdd a j.succ from Fin.ext rfl]
          simp only [L,H,joinVectors,Fin.addCases_left,Fin.cases_succ,V]
        · intro j
          rw [show Fin.cast sz (Fin.natAdd 2 j).succ=Fin.natAdd (2+1) j from Fin.ext (by simp;omega)]
          simp only [L,H,joinVectors,Fin.addCases_right,Fin.cases_succ]
    exact E ▸ independent_rows_cast sz L Li
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have wn C (cm : C∈base) l : dot (P.W0 l) (v C)=0 := geo.2.1 _ cm _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ cm) l
  have HW l k : dot (P.W0 l) (H k)=0 :=
    Fin.cases (motive:=fun k=>dot (P.W0 l) (H k)=0) ((p j).Wval l)
      (fun k=>Fin.addCases (motive:=fun k=>dot (P.W0 l) (H k.succ)=0)
        (fun j=>by simpa only [H,Fin.cases_succ,joinVectors,Fin.addCases_left] using wn (D j) (B.dm (Gd j)) l)
        (fun j=>by simpa only [H,Fin.cases_succ,joinVectors,Fin.addCases_right,matchT] using
          (wn _ (B.am (pick j).1 (pick j).2) l)) k) k
  let g := fun t d=>compactSiteWeight (fun _ : Fin 1=>Z t (D d)) 0
  have gz d : RealConverges (fun t=>g t d) 0 := B.dz (Gd d) ▸ P.iw _ (B.dm (Gd d))
  obtain ⟨RA⟩ := (P.cov i).centered P.WL P.frame (B.am i) iz (B.lp i) (B.lm i) (B.lz i) (fun l=>P.iv _ (B.am i l))
  obtain ⟨RB⟩ := (P.cov j).centered P.WL P.frame (B.am j) jz (B.lp j) (B.lm j) (B.lz j) (fun l=>P.iv _ (B.am j l))
  have Di : Function.Injective D := fun _ _ e=>Gi (B.di e)
  obtain ⟨J,α,αp,αm,αrate,αprobe,gscale,cal,gp,van,room,cRoom,cL⟩ := dual_simplex_guard_family_physical_calibrated P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G
    K0 P.frame sp X Y D (B.am i) (B.am j) (fun k=>B.dm (Gd k)) (B.ai i) (B.ai j) Di
    (B.dis j i (Ne.symm ij)) (fun k=>B.da (Gd k) i) (fun k=>B.da (Gd k) j)
    v (p i) (p j) RA RB iz jz r u rp up rel HI (fun k=>gz k) (fun k=>P.iv _ (B.dm (Gd k)))
  let M := entryJoin3 X Y D
  have XYi : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) X Y) :=
    fin_join_injective_disjoint X Y (B.ai i) (B.ai j) (B.dis i j ij)
  have guardsVs (a : Fin 2) l : Fin.addCases (motive:=fun _=>CentroidBlock m) X Y l≠D a :=
    Fin.addCases (motive:=fun l=>Fin.addCases (motive:=fun _=>CentroidBlock m) X Y l≠D a)
      (fun u=>by simpa only [Fin.addCases_left] using Ne.symm (B.da (Gd a) i u))
      (fun u=>by simpa only [Fin.addCases_right] using Ne.symm (B.da (Gd a) j u)) l
  have Mi : Function.Injective M := fin_join_injective_disjoint _ _ XYi Di (fun l z=>guardsVs z l)
  have Mm z : M z∈base := by
    refine Fin.addCases (motive:=fun z=>M z∈base) ?_ ?_ z
    · intro z
      refine Fin.addCases (motive:=fun z=>M (Fin.castAdd 2 z)∈base) ?_ ?_ z
      · intro z;simpa only [M,entryJoin3_left] using B.am i z
      · intro z;simpa only [M,entryJoin3_middle] using B.am j z
    · intro z;simpa only [M,entryJoin3_right] using B.dm (Gd z)
  have Fd l z : B.F l≠M z := by
    refine Fin.addCases (motive:=fun z=>B.F l≠M z) ?_ ?_ z
    · intro z
      refine Fin.addCases (motive:=fun z=>B.F l≠M (Fin.castAdd 2 z)) ?_ ?_ z
      · intro z;simpa only [M,entryJoin3_left] using B.fa l i z
      · intro z;simpa only [M,entryJoin3_middle] using B.fa l j z
    · intro z;simpa only [M,entryJoin3_right] using Ne.symm (B.df (Gd z) l)
  have Hy k f : dot (H k) (y f)=0 := Fin.cases (motive:=fun k=>dot (H k) (y f)=0)
    (jy f) (fun k=>Fin.addCases (motive:=fun k=>dot (H k.succ) (y f)=0)
      (fun j=>by simpa only [H,Fin.cases_succ,joinVectors,Fin.addCases_left] using dy j f)
      (fun j=>by
        change dot (joinVectors (fun k=>v (D k)) tails (Fin.natAdd 2 j)) (y f)=0
        rw [show joinVectors (fun k=>v (D k)) tails (Fin.natAdd 2 j)=tails j from Fin.addCases_right j,matchT]
        simpa only [Fin.addCases_right] using geom.2.1 j (Fin.natAdd B.q f)) k) k
  let τ := fun t=>t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  have hist a b (ne : a≠b) : NestedDirectedSharpGauges (fun t=>s (τ t)) (fun t=>α t a) (fun t=>α t b)
      (fun t=>K-dot (Z (τ t) (M a)) (Z (τ t) (M b))) := by
    apply directed_sharp_gauges_of_exact_rate _ _ _ _ (fun t=>sp (τ t)) (fun t=>αp t a) (fun t=>αp t b)
    simpa only [zeroSelfDeficit,ne,ite_false,τ,M] using αrate a b
  let step : ActivatedSimplexGuards P.W Z P.o good s K P.H P.Q P.S P.G P.frame M H :=
    ⟨τ,ts,α,αp,αm,αrate,αprobe,gscale,gp,van,room,(fun a b ne=>Or.inr (hist a b ne)),cal,cL,cRoom⟩
  have lift z (hz : dot (p j).val z=0) (gz : ∀ a,dot (v (D a)) z=0)
      (iz : ∀ a : Fin (B.k i),dot (v (X a.succ)) z=0) (jz : ∀ a : Fin (B.k j),dot (v (Y a.succ)) z=0)
      a : dot (H a) z=0 :=
    Fin.cases (motive:=fun a=>dot (H a) z=0) hz
      (fun a=>Fin.addCases (motive:=fun a=>dot (H a.succ) z=0)
        (fun a=>by simpa only [H,Fin.cases_succ,joinVectors,Fin.addCases_left] using gz a)
        (fun a=>Fin.addCases (motive:=fun a=>dot (H (Fin.natAdd 2 a).succ) z=0)
          (fun a=>by simpa only [H,tails,Fin.cases_succ,joinVectors,Fin.addCases_right,Fin.addCases_left] using iz a)
          (fun a=>by simpa only [H,tails,Fin.cases_succ,joinVectors,Fin.addCases_right] using jz a) a) a) a
  exact ⟨HI,HW,Hy,Mm,Mi,Fd,lift,step,J,fun _=>rfl⟩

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
