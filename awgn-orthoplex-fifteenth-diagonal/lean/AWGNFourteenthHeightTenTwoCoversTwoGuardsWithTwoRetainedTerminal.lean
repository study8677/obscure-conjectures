import AWGNFourteenthTwoRetainedTailPick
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
theorem FourteenthLowFamilyLabelsSevenResidual.height_ten_two_covers_two_guards_with_two_retained_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j k l : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k) (il : i≠l) (jl : j≠l) (kl : k≠l)
    (rk : (B.k i+B.k j)+(B.k k+B.k l)=4) (hb : B.b=2)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (u : Fin B.b→R) (rp : 0<r) (up : ∀ k,0<u k)
    (rel : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a+coordinates (fun k=>v (B.D k)) u a=0)
    (VI : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun k=>v (B.D k))))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (jy : ∀ k,dot (P.cov j).pk.val (y k)=0)
    (dy : ∀ k f,dot (v (B.D k)) (y f)=0)
    (jp : ∀ z,z=k∨z=l→dot (P.cov j).pk.val (P.cov z).pk.val=0)
    (dp : ∀ d z,z=k∨z=l→dot (v (B.D d)) (P.cov z).pk.val=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  classical
  let p := fun l=>(P.cov l).pk
  let X := B.A i
  let Y := B.A j
  let D := B.D
  let good := fun D=>D∈base
  let a := B.k i+B.k j
  let tails : Fin a→Fin (n+7)→R := joinVectors (fun u : Fin (B.k i)=>v (X u.succ)) (fun u : Fin (B.k j)=>v (Y u.succ))
  let pick : Fin a→Sigma (fun u : Fin B.q=>Fin (B.k u+1)) := Fin.addCases
    (motive:=fun _=>Sigma (fun u : Fin B.q=>Fin (B.k u+1))) (fun u=>⟨i,u.succ⟩) (fun u=>⟨j,u.succ⟩)
  let H : Fin ((B.b+a)+1)→Fin (n+7)→R := Fin.cases (p j).val (joinVectors (fun k=>v (D k)) tails)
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
  let V : Fin (B.b+1)→Fin (n+7)→R := Fin.cases (p j).val (fun k=>v (D k))
  let L := joinVectors V tails
  have Li : CoordinateIndependent L :=
    AwgnFieldProjection.independent_orthogonal_join _ _ VI
      (AwgnFieldProjection.independent_orthogonal_join _ _ (B.tail_independent i) (B.tail_independent j)
        (fun a b=>B.ao i j ij a.succ b.succ))
      (fun k l=>Fin.cases (motive:=fun k=>dot (V k) (tails l)=0)
        (by rw [dot_comm,matchT];simpa only [Fin.addCases_left,V,Fin.cases_zero] using geom.2.1 l (Fin.castAdd f j))
        (fun u=>by rw [dot_comm,matchT];simpa only [V,Fin.cases_succ,D] using B.ed (pick l).1 (pick l).2 u) k)
  have sz : (B.b+a)+1=B.b+1+a := by omega
  have HI : CoordinateIndependent H := by
    have E : (fun k=>L (Fin.cast sz k))=H := by
      funext k
      refine Fin.cases (motive:=fun k=>L (Fin.cast sz k)=H k) ?_ ?_ k
      · rw [show Fin.cast sz (0:Fin ((B.b+a)+1))=Fin.castAdd a (0:Fin (B.b+1)) from Fin.ext rfl]
        simp only [L,joinVectors,Fin.addCases_left]
        rfl
      · intro k
        refine Fin.addCases (motive:=fun k=>L (Fin.cast sz k.succ)=H k.succ) ?_ ?_ k
        · intro j
          rw [show Fin.cast sz (Fin.castAdd a j).succ=Fin.castAdd a j.succ from Fin.ext rfl]
          simp only [L,H,joinVectors,Fin.addCases_left,Fin.cases_succ,V]
        · intro j
          rw [show Fin.cast sz (Fin.natAdd B.b j).succ=Fin.natAdd (B.b+1) j from Fin.ext (by simp;omega)]
          simp only [L,H,joinVectors,Fin.addCases_right,Fin.cases_succ]
    exact E ▸ independent_rows_cast sz L Li
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have wn C (cm : C∈base) l : dot (P.W0 l) (v C)=0 := geo.2.1 _ cm _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ cm) l
  have HW l k : dot (P.W0 l) (H k)=0 :=
    Fin.cases (motive:=fun k=>dot (P.W0 l) (H k)=0) ((p j).Wval l)
      (fun k=>Fin.addCases (motive:=fun k=>dot (P.W0 l) (H k.succ)=0)
        (fun j=>by simpa only [H,Fin.cases_succ,joinVectors,Fin.addCases_left] using wn (D j) (B.dm j) l)
        (fun j=>by simpa only [H,Fin.cases_succ,joinVectors,Fin.addCases_right,matchT] using
          (wn _ (B.am (pick j).1 (pick j).2) l)) k) k
  let g := fun t d=>compactSiteWeight (fun _ : Fin 1=>Z t (B.D d)) 0
  have gz d : RealConverges (fun t=>g t d) 0 := B.dz d ▸ P.iw _ (B.dm d)
  obtain ⟨RA⟩ := (P.cov i).centered P.WL P.frame (B.am i) iz (B.lp i) (B.lm i) (B.lz i) (fun l=>P.iv _ (B.am i l))
  obtain ⟨RB⟩ := (P.cov j).centered P.WL P.frame (B.am j) jz (B.lp j) (B.lm j) (B.lz j) (fun l=>P.iv _ (B.am j l))
  have Di : Function.Injective D := B.di
  obtain ⟨J,α,αp,αm,αrate,αprobe,gg,cal,gp,van,room,cRoom,cL⟩ := dual_simplex_guard_family_physical_calibrated P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G
    K0 P.frame sp X Y D (B.am i) (B.am j) (fun k=>B.dm k) (B.ai i) (B.ai j) Di
    (B.dis j i (Ne.symm ij)) (fun k=>B.da k i) (fun k=>B.da k j)
    v (p i) (p j) RA RB iz jz r u rp up rel HI (fun k=>gz k) (fun k=>P.iv _ (B.dm k))
  let M := entryJoin3 X Y D
  have XYi : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) X Y) :=
    fin_join_injective_disjoint X Y (B.ai i) (B.ai j) (B.dis i j ij)
  have guardsVs (a : Fin B.b) l : Fin.addCases (motive:=fun _=>CentroidBlock m) X Y l≠B.D a :=
    Fin.addCases (motive:=fun l=>Fin.addCases (motive:=fun _=>CentroidBlock m) X Y l≠B.D a)
      (fun u=>by simpa only [Fin.addCases_left] using Ne.symm (B.da a i u))
      (fun u=>by simpa only [Fin.addCases_right] using Ne.symm (B.da a j u)) l
  have Mi : Function.Injective M := fin_join_injective_disjoint _ _ XYi Di (fun l z=>guardsVs z l)
  have Mm z : M z∈base := by
    refine Fin.addCases (motive:=fun z=>M z∈base) ?_ ?_ z
    · intro z
      refine Fin.addCases (motive:=fun z=>M (Fin.castAdd B.b z)∈base) ?_ ?_ z
      · intro z;simpa only [M,entryJoin3_left] using B.am i z
      · intro z;simpa only [M,entryJoin3_middle] using B.am j z
    · intro z;simpa only [M,entryJoin3_right] using B.dm z
  have Fd l z : B.F l≠M z := by
    refine Fin.addCases (motive:=fun z=>B.F l≠M z) ?_ ?_ z
    · intro z
      refine Fin.addCases (motive:=fun z=>B.F l≠M (Fin.castAdd B.b z)) ?_ ?_ z
      · intro z;simpa only [M,entryJoin3_left] using B.fa l i z
      · intro z;simpa only [M,entryJoin3_middle] using B.fa l j z
    · intro z;simpa only [M,entryJoin3_right] using Ne.symm (B.df z l)
  have Hy k f : dot (H k) (y f)=0 := Fin.cases (motive:=fun k=>dot (H k) (y f)=0)
    (jy f) (fun k=>Fin.addCases (motive:=fun k=>dot (H k.succ) (y f)=0)
      (fun j=>by simpa only [H,Fin.cases_succ,joinVectors,Fin.addCases_left] using dy j f)
      (fun j=>by
        change dot (joinVectors (fun k=>v (D k)) tails (Fin.natAdd B.b j)) (y f)=0
        rw [show joinVectors (fun k=>v (D k)) tails (Fin.natAdd B.b j)=tails j from Fin.addCases_right j,matchT]
        simpa only [Fin.addCases_right] using geom.2.1 j (Fin.natAdd B.q f)) k) k
  let τ := fun t=>t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  have hist a b (ne : a≠b) : NestedDirectedSharpGauges (fun t=>s (τ t)) (fun t=>α t a) (fun t=>α t b)
      (fun t=>K-dot (Z (τ t) (M a)) (Z (τ t) (M b))) := by
    apply directed_sharp_gauges_of_exact_rate _ _ _ _ (fun t=>sp (τ t)) (fun t=>αp t a) (fun t=>αp t b)
    simpa only [zeroSelfDeficit,ne,ite_false,τ,M] using αrate a b
  let step : ActivatedSimplexGuards P.W Z P.o good s K P.H P.Q P.S P.G P.frame M H :=
    ⟨τ,ts,α,αp,αm,αrate,αprobe,gg,gp,van,room,(fun a b ne=>Or.inr (hist a b ne)),cal,cL,cRoom⟩

  let I := twoRetainedOwners k l
  let pick' := twoRetainedTailPick B.k k l
  have Ii := twoRetainedOwners_injective kl
  have ti := B.two_retained_tail_pick_independent k l kl
  let T := fun a=>v (B.A (I (pick' a).1) (pick' a).2)
  let Head := joinVectors H T
  have noti z : I z≠i := Fin.cases (motive:=fun z=>I z≠i) (Ne.symm ik) (fun _=>Ne.symm il) z
  have notj z : I z≠j := Fin.cases (motive:=fun z=>I z≠j) (Ne.symm jk) (fun _=>Ne.symm jl) z
  have iskl z : I z=k∨I z=l := Fin.cases (motive:=fun z=>I z=k∨I z=l) (Or.inl rfl) (fun _=>Or.inr rfl) z
  have tpick := simplex_family_compact_pair_geometry (fun l=>B.k l+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a=>⟨I (pick' a).1,(pick' a).2⟩) id (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
  have mix z l : dot (H z) (T l)=0 := by
    refine Fin.cases (motive:=fun z=>dot (H z) (T l)=0) ?_ ?_ z
    · rw [show H 0=(p j).val from rfl,dot_comm]
      simpa only [T,Fin.addCases_left] using tpick.2.1 l (Fin.castAdd f j)
    · intro z
      refine Fin.addCases (motive:=fun z=>dot (H z.succ) (T l)=0) ?_ ?_ z
      · intro d
        simp only [H,Fin.cases_succ,joinVectors,Fin.addCases_left]
        exact (dot_comm _ _).trans (B.ed _ (pick' l).2 d)
      · intro u
        simp only [H,Fin.cases_succ,joinVectors,Fin.addCases_right]
        rw [matchT]
        refine Fin.addCases (motive:=fun u=>dot (v (B.A (pick u).1 (pick u).2)) (T l)=0) ?_ ?_ u
        · intro d
          rw [show pick (Fin.castAdd (B.k j) d)=⟨i,d.succ⟩ from Fin.addCases_left d]
          exact B.ao i _ (Ne.symm (noti _)) d.succ (pick' l).2
        · intro d
          rw [show pick (Fin.natAdd (B.k i) d)=⟨j,d.succ⟩ from Fin.addCases_right d]
          exact B.ao j _ (Ne.symm (notj _)) d.succ (pick' l).2
  have DI : CoordinateIndependent Head :=
    AwgnFieldProjection.independent_orthogonal_join _ _ HI ti mix
  have DW z l : dot (P.W0 z) (Head l)=0 :=
    Fin.addCases (motive:=fun l=>dot (P.W0 z) (Head l)=0)
      (fun l=>by simpa only [Head,joinVectors,Fin.addCases_left] using HW z l)
      (fun l=>by simpa only [Head,joinVectors,Fin.addCases_right,T] using wn _ (B.am _ (pick' l).2) z) l
  have Dp b a : dot (Head a) (p (I b)).val=0 := by
    refine Fin.addCases (motive:=fun a=>dot (Head a) (p (I b)).val=0) ?_ ?_ a
    · intro z
      simp only [Head,joinVectors,Fin.addCases_left]
      refine Fin.cases (motive:=fun z=>dot (H z) (p (I b)).val=0) (jp _ (iskl b)) ?_ z
      intro z
      refine Fin.addCases (motive:=fun z=>dot (H z.succ) (p (I b)).val=0) ?_ ?_ z
      · intro d
        simpa only [H,Fin.cases_succ,joinVectors,Fin.addCases_left] using dp d _ (iskl b)
      · intro u
        change dot (joinVectors (fun d=>v (D d)) tails (Fin.natAdd B.b u)) (p (I b)).val=0
        rw [show joinVectors (fun d=>v (D d)) tails (Fin.natAdd B.b u)=tails u from Fin.addCases_right u,matchT]
        simpa only [Fin.addCases_left] using geom.2.1 u (Fin.castAdd f (I b))
    · intro z
      simpa only [Head,joinVectors,Fin.addCases_right,T,Fin.addCases_left] using tpick.2.1 z (Fin.castAdd f (I b))
  have Dy i j : dot (Head i) (y j)=0 :=
    Fin.addCases (motive:=fun i=>dot (Head i) (y j)=0)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_left] using Hy i j)
      (fun i=>by simpa only [Head,joinVectors,Fin.addCases_right,T] using tpick.2.1 i (Fin.natAdd B.q j)) i
  have keptDis b u v : B.A (I b) u≠M v := by
    refine Fin.addCases (motive:=fun v=>B.A (I b) u≠M v) ?_ ?_ v
    · intro v
      refine Fin.addCases (motive:=fun v=>B.A (I b) u≠M (Fin.castAdd B.b v)) ?_ ?_ v
      · intro v
        simpa only [M,entryJoin3_left] using B.dis (I b) i (noti b) u v
      · intro v
        simpa only [M,entryJoin3_middle] using B.dis (I b) j (notj b) u v
    · intro v
      simpa only [M,entryJoin3_right,D] using Ne.symm (B.da v (I b) u)
  have ar : ((B.k i+1)+(B.k j+1))+B.b=(((B.k i+1)+(B.k j+1))+1)+1 := by omega
  let cast := Fin.cast ar.symm
  have inj : Function.Injective (fun t=>M (cast t)) := fun _ _ h=>Fin.ext (congrArg (fun t : Fin (((B.k i+1)+(B.k j+1))+B.b)=>t.val) (Mi h))
  exact B.history_covers_full_span I Ii pick' P sp y yl (by dsimp [a];omega)
    (step.castSites ar) (fun a=>Mm (cast a)) inj (fun z a b=>keptDis z a (cast b)) (fun a b=>Fd a (cast b)) DI DW Dy Dp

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
