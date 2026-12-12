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
theorem FourteenthLowFamilyLabelsSevenResidual.height_nine_two_covers_two_selected_guards_with_retained_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (rk : B.k i+B.k j+B.k k=3)
    (Gd : Fin 2→Fin B.b) (Gi : Function.Injective Gd) (d : Fin B.b) (out : ∀ a,Gd a≠d)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (u : Fin 2→R) (rp : 0<r) (up : ∀ k,0<u k)
    (rel : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a+coordinates (fun k=>v (B.D (Gd k))) u a=0)
    (VI : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun k=>v (B.D (Gd k)))))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (jy : ∀ k,dot (P.cov j).pk.val (y k)=0)
    (dy : ∀ k f,dot (v (B.D (Gd k))) (y f)=0)
    (jp : dot (P.cov j).pk.val (P.cov k).pk.val=0)
    (dp : ∀ c,dot (v (B.D (Gd c))) (P.cov k).pk.val=0)
    (jg : dot (P.cov j).pk.val (v (B.D d))=0)
    (gg : ∀ c,dot (v (B.D (Gd c))) (v (B.D d))=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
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
  have keptDis u b : B.A k u≠M b := by
    refine Fin.addCases (motive:=fun b=>B.A k u≠M b) ?_ ?_ b
    · intro b
      refine Fin.addCases (motive:=fun b=>B.A k u≠M (Fin.castAdd 2 b)) ?_ ?_ b
      · intro b;simpa only [M,entryJoin3_left] using B.dis k i (Ne.symm ik) u b
      · intro b;simpa only [M,entryJoin3_middle] using B.dis k j (Ne.symm jk) u b
    · intro b
      simpa only [M,entryJoin3_right,D] using Ne.symm (B.da (Gd b) k u)
  have gDis b : B.D d≠M b := by
    refine Fin.addCases (motive:=fun b=>B.D d≠M b) ?_ ?_ b
    · intro b
      refine Fin.addCases (motive:=fun b=>B.D d≠M (Fin.castAdd 2 b)) ?_ ?_ b
      · intro b;simpa only [M,entryJoin3_left] using B.da d i b
      · intro b;simpa only [M,entryJoin3_middle] using B.da d j b
    · intro b eq
      have zz : B.D d=B.D (Gd b) := by simpa only [M,entryJoin3_right,D] using eq
      exact out b ((B.di zz).symm)
  have lift (z : Fin (n+7)→R) (jr : dot (p j).val z=0)
      (gz : ∀ c,dot (v (D c)) z=0) (tz : ∀ c,dot (tails c) z=0) b : dot (H b) z=0 :=
    Fin.cases (motive:=fun b=>dot (H b) z=0) jr
      (fun b=>Fin.addCases (motive:=fun b=>dot (H b.succ) z=0)
        (fun b=>by simpa only [H,Fin.cases_succ,joinVectors,Fin.addCases_left] using gz b)
        (fun b=>by simpa only [H,Fin.cases_succ,joinVectors,Fin.addCases_right] using tz b) b) b
  have keepGeom u := simplex_family_compact_pair_geometry (fun l=>B.k l+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun _ : Fin 1=>⟨k,u⟩) id (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
  have kM u : dot (v (B.A k u)) (p j).val=0 := by
    simpa only [Fin.addCases_left] using (keepGeom u).2.1 0 (Fin.castAdd f j)
  have kT u c : dot (tails c) (v (B.A k u))=0 := Fin.addCases (motive:=fun c=>dot (tails c) (v (B.A k u))=0)
    (fun c=>by simpa only [tails,joinVectors,Fin.addCases_left,X] using B.ao i k ik c.succ u)
    (fun c=>by simpa only [tails,joinVectors,Fin.addCases_right,Y] using B.ao j k jk c.succ u) c
  have kr b u : dot (H b) (v (B.A k u))=0 :=
    lift _ ((dot_comm _ _).trans (kM u)) (fun c=>(dot_comm _ _).trans (B.ed k u (Gd c))) (kT u) b
  have kp' b : dot (H b) (p k).val=0 := lift _ jp dp
    (fun c=>by rw [matchT];simpa only [Fin.addCases_left] using geom.2.1 c (Fin.castAdd f k)) b
  have kg b : dot (H b) (v (B.D d))=0 := lift _ jg gg
    (fun c=>by rw [matchT]; exact B.ed (pick c).1 (pick c).2 d) b
  have ar : ((B.k i+1)+(B.k j+1))+2=(((B.k i+1)+(B.k j+1))+1)+1 := by omega
  let cast := Fin.cast ar.symm
  have inj : Function.Injective (fun t=>M (cast t)) := fun _ _ h=>Fin.ext (congrArg (fun t : Fin (((B.k i+1)+(B.k j+1))+2)=>t.val) (Mi h))
  have rank : ((2+a)+1)+B.k k=6 := by dsimp [a];omega
  apply B.history_one_cover_guard_line_closes_with_lineage k i (Ne.symm ik) d P K0 sp y yl rank
    (step.castSites ar) (fun a=>Mm (cast a)) inj (fun a b=>Fd a (cast b))
    (fun a b=>keptDis a (cast b)) (fun b=>gDis (cast b)) HI HW Hy kr kp' kg
  intro L' σ ss Q _φ _fs _sync b
  let C := B.activatesOneSites k d
  have sep A' (ak : ∀ b,A'≠B.A k b) (ad : A'≠B.D d) b : A'≠C b :=
    Fin.addCases (motive:=fun b=>A'≠C b)
      (fun b=>by simpa only [C,activatesOneSites,Fin.addCases_left] using ak b)
      (fun _=>by simpa only [C,activatesOneSites,Fin.addCases_right] using ad) b
  have si u b : B.A i u≠C b := sep _ (B.dis i k ik u) (Ne.symm (B.da d i u)) b
  have sj u b : B.A j u≠C b := sep _ (B.dis j k jk u) (Ne.symm (B.da d j u)) b
  have sg u b : D u≠C b := sep _ (B.da (Gd u) k) (fun eq=>out u (B.di eq)) b
  let ρ := fun t=>L'.σ (σ t)
  have rs := strict_steps_compose_sequences L'.σ σ L'.ss ss
  have pPol l (lz : (p l).weight=0) (ll : ∀ a b,B.A l a≠C b) : dot (p l).val Q.val≤0 := by
    let q := p l
    have eq : q.val=(fun j=> -((1:R)*(-q.val j))) := by funext j;grind only
    let sponsor := (HistoricalGuardSponsor.ofCover q (B.am l) sp
        (fun j=> -q.val j) (1:R) (by grind only) lz eq).along ρ rs
    exact Q.polarOfDisjointCompactSponsor sp q.val sponsor ll
  let V0 : Fin 4→Fin (n+7)→R := Fin.cases (p i).val (Fin.cases (p j).val (fun d=>v (D d)))
  let c : Fin 4→R := Fin.cases 1 (Fin.cases r u)
  have cP q : 0<c q := Fin.cases (motive:=fun q=>0<c q) (by change (0:R)<1;grind only)
    (Fin.cases (motive:=fun q=>0<c q.succ) rp up) q
  have cZ : coordinates V0 c=(fun _=>0) := by
    funext b
    have h := rel b
    simp only [coordinates,AwgnFieldProjection.finSum_succ (n:=3),AwgnFieldProjection.finSum_succ (n:=2),
      V0,c,Fin.cases_zero,Fin.cases_succ,Lean.Grind.Semiring.one_mul]
    change (p i).val b+r*(p j).val b+coordinates (fun d=>v (D d)) u b=0 at h
    change _+(_+coordinates (fun d=>v (D d)) u b)=0
    grind only
  have vo q : dot (V0 q) Q.val=0 := positive_dependency_polar_is_orthogonal V0 c cP cZ Q.val
    (Fin.cases (motive:=fun q=>dot (V0 q) Q.val≤0) (pPol i iz si)
      (Fin.cases (motive:=fun q=>dot (V0 q.succ) Q.val≤0) (pPol j jz sj)
        (fun d=>Q.polar _ (B.dm (Gd d)) (sg d) (B.dz (Gd d))))) q
  have ti a : dot (v (B.A i a)) Q.val=0 :=
    Q.orthogonalPositiveCore (B.A i) (B.am i) (B.az i) si (B.l i) (B.lp i) (B.lz i) a
  have tj a : dot (v (B.A j a)) Q.val=0 :=
    Q.orthogonalPositiveCore (B.A j) (B.am j) (B.az j) sj (B.l j) (B.lp j) (B.lz j) a
  have zz a : dot (tails a) Q.val=0 := Fin.addCases (motive:=fun a=>dot (tails a) Q.val=0)
    (fun a=>by simpa only [tails,joinVectors,Fin.addCases_left,X] using ti a.succ)
    (fun a=>by simpa only [tails,joinVectors,Fin.addCases_right,Y] using tj a.succ) a
  exact lift _ (vo 1) (fun d=>vo d.succ.succ) zz b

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
