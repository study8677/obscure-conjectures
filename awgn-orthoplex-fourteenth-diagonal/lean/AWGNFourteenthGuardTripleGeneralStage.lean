import AWGNIndependentTwoBeforeTails
import AWGNFourteenthLowVariableSimplexLabelsSevenResidual
import AWGNCodimTwoThreeDivergenceRoutes
import AWGNDualSimplexSingletonPhysicalTargetSixResidual
import AWGNAnyOrthogonalThreeFamilyFullSpanSix
import AWGNStableGroupWitnessFromHead
import AWGNTwelfthRankThreeFirstMixedGuardDispatch
import AWGNDualSimplexSingletonPhysicalCalibrated
import AWGNNestedSharpFromActualRate

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors finSum)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 26000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_guard_triple_general_stage {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j : Fin B.q) (ij : i≠j)
    (d : Fin B.b) (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)))
    (ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d))))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let M := entryJoin3 (B.A i) (B.A j) (fun _ : Fin 1=>B.D d)
    let E := Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d))
      (joinVectors (fun a : Fin (B.k i)=>v (B.A i a.succ)) (fun a : Fin (B.k j)=>v (B.A j a.succ))))
    CoordinateIndependent E ∧
    (∀ l t,dot (P.W0 l) (E t)=0) ∧
    (∀ x : Fin (n+7)→R,
      dot (P.cov j).pk.val x=0→dot (v (B.D d)) x=0→
      (∀ t : Fin (B.k i),dot (v (B.A i t.succ)) x=0)→
      (∀ t : Fin (B.k j),dot (v (B.A j t.succ)) x=0)→∀ u,dot (E u) x=0) ∧
    (∀ a,M a∈base) ∧ Function.Injective M ∧
    (∀ D : CentroidBlock m,(∀ a,D≠B.A i a)→(∀ a,D≠B.A j a)→D≠B.D d→∀ a,D≠M a) ∧
    Nonempty (ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M E) := by
  intro M0 E0
  classical
  obtain ⟨a,b,c,ap,bp,cp,rel⟩ := tri
  let r := b/a
  let u := c/a
  have rp : 0<r := (dual_positive_quantities_nonzero _ _ bp ap).2.2.2
  have up : 0<u := (dual_positive_quantities_nonzero _ _ cp ap).2.2.2
  let good := fun D=>D∈base
  let D := B.D d
  let p := fun i=>(P.cov i).pk
  let q := (p j).val
  let A := B.A i
  let B1 := B.A j
  have cancel x : (p i).val x+r*q x+u*v D x=0 := by
    have G := awgn_normalize_quad a b c 0 ((p i).val x) (q x) (v D x) 0 ap
      (by simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using rel x)
    simpa only [r,u,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using G
  let T := joinVectors (fun x : Fin (B.k i)=>v (A x.succ)) (fun x : Fin (B.k j)=>v (B1 x.succ))
  let E : Fin (((B.k i+B.k j)+1)+1)→Fin (n+7)→R := Fin.cases q (Fin.cases (v D) T)
  have gg := fun i=>simplex_family_compact_pair_geometry (fun i=>B.k i+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k i)=>⟨i,a.succ⟩) id (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have norm (D : CentroidBlock m) (dg : good D) a : dot (P.W0 a) (v D)=0 := geo.2.1 _ dg _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) a
  have qA i (a : Fin (B.k i)) : dot q (v (B.A i a.succ))=0 := by
    rw [dot_comm]
    simpa only [q,Fin.addCases_left] using (gg i).2.1 a (Fin.castAdd f j)
  have dT t : dot (v D) (T t)=0 := Fin.addCases (motive:=fun t=>dot (v D) (T t)=0)
    (fun t=>by simpa only [T,joinVectors,Fin.addCases_left,dot_comm (v D)] using B.ed i t.succ d)
    (fun t=>by simpa only [T,joinVectors,Fin.addCases_right,dot_comm (v D)] using B.ed j t.succ d) t
  have qT t : dot q (T t)=0 := Fin.addCases (motive:=fun t=>dot q (T t)=0)
    (fun t=>by simpa only [T,joinVectors,Fin.addCases_left] using qA i t)
    (fun t=>by simpa only [T,joinVectors,Fin.addCases_right] using qA j t) t
  have ti : CoordinateIndependent T := AwgnFieldProjection.independent_orthogonal_join _ _
    (B.tail_independent i) (B.tail_independent j) (fun a b=>B.ao i j ij a.succ b.succ)
  have EI : CoordinateIndependent E := independent_two_then_tail q (v D) T ind ti
    qT dT
  have EW a b : dot (P.W0 a) (E b)=0 := Fin.cases (motive:=fun b=>dot (P.W0 a) (E b)=0) ((p j).Wval a)
    (Fin.cases (motive:=fun b=>dot (P.W0 a) (E b.succ)=0) (norm D (B.dm d) a)
      (fun t=>Fin.addCases (motive:=fun t=>dot (P.W0 a) (T t)=0)
        (fun l=>by simpa only [T,joinVectors,Fin.addCases_left] using norm (A l.succ) (B.am i l.succ) a)
        (fun l=>by simpa only [T,joinVectors,Fin.addCases_right] using norm (B1 l.succ) (B.am j l.succ) a) t)) b
  have ext (x : Fin (n+7)→R) (qx : dot q x=0) (dx : dot (v D) x=0)
      (ax : ∀ t : Fin (B.k i),dot (v (A t.succ)) x=0)
      (bx : ∀ t : Fin (B.k j),dot (v (B1 t.succ)) x=0) u : dot (E u) x=0 :=
    Fin.cases (motive:=fun u=>dot (E u) x=0) qx
      (Fin.cases (motive:=fun u=>dot (E u.succ) x=0) dx
        (fun t=>Fin.addCases (motive:=fun t=>dot (T t) x=0)
          (fun t=>by simpa only [T,joinVectors,Fin.addCases_left] using ax t)
          (fun t=>by simpa only [T,joinVectors,Fin.addCases_right] using bx t) t)) u
  have mg : ∀ a,M0 a∈base := by
    intro a
    refine Fin.addCases (motive:=fun a=>M0 a∈base) ?_ ?_ a
    · intro a
      refine Fin.addCases (motive:=fun a=>M0 (Fin.castAdd 1 a)∈base) ?_ ?_ a
      · intro a;simpa only [M0,entryJoin3_left] using B.am i a
      · intro a;simpa only [M0,entryJoin3_middle] using B.am j a
    · intro a;simpa only [M0,entryJoin3_right] using B.dm d
  let C0 := Fin.addCases (motive:=fun _=>CentroidBlock m) A B1
  have ci : Function.Injective C0 := fin_join_injective_disjoint _ _ (B.ai i) (B.ai j) (B.dis i j ij)
  have cd a : C0 a≠D := Fin.addCases (motive:=fun a=>C0 a≠D)
    (fun a=>by simpa only [C0,Fin.addCases_left] using Ne.symm (B.da d i a))
    (fun a=>by simpa only [C0,Fin.addCases_right] using Ne.symm (B.da d j a)) a
  have mi : Function.Injective M0 := append_reserved_owner_injective C0 D ci cd
  have sep (d' : CentroidBlock m) (da : ∀ a,d'≠B.A i a) (db : ∀ b,d'≠B.A j b)
      (dd : d'≠B.D d) a : d'≠M0 a := by
    refine Fin.addCases (motive:=fun a=>d'≠M0 a) ?_ ?_ a
    · intro a
      refine Fin.addCases (motive:=fun a=>d'≠M0 (Fin.castAdd 1 a)) ?_ ?_ a
      · intro a;simpa only [M0,entryJoin3_left] using da a
      · intro a;simpa only [M0,entryJoin3_middle] using db a
    · intro a;simpa only [M0,entryJoin3_right] using dd
  obtain ⟨Ri⟩ := (P.cov i).centered P.WL P.frame (B.am i) iz (B.lp i) (B.lm i) (B.lz i) (fun a=>P.iv _ (B.am i a))
  obtain ⟨Rj⟩ := (P.cov j).centered P.WL P.frame (B.am j) jz (B.lp j) (B.lm j) (B.lz j) (fun a=>P.iv _ (B.am j a))
  have dz : RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) 0 :=
    B.dz d ▸ P.iw _ (B.dm d)
  obtain ⟨J,γ,γp,γm,rate,pr,g,Cal,gp,small,sr,room,CL⟩ :=
    dual_simplex_singleton_physical_calibrated P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G
      K0 P.frame sp A B1 D (B.am i) (B.am j) (B.dm d) (B.ai i) (B.ai j) (B.dis j i (Ne.symm ij))
      (B.da d i) (B.da d j) v (p i) (p j) Ri Rj iz jz r u rp up cancel EI dz (P.iv _ (B.dm d))
  let σ := fun t=>t+J
  have strict : AwgnBisection.StrictSteps σ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  have history a b (ne : a≠b) : NestedDirectedSharpGauges (fun t=>s (σ t)) (fun t=>γ t a) (fun t=>γ t b)
      (fun t=>K-dot (Z (σ t) (M0 a)) (Z (σ t) (M0 b))) := by
    apply directed_sharp_gauges_of_exact_rate _ _ _ _ (fun t=>sp (σ t)) (fun t=>γp t a) (fun t=>γp t b)
    have F : (fun t=>zeroSelfDeficit (fun l=>Z (σ t) (M0 l)) K a b)=
        (fun t=>K-dot (Z (σ t) (M0 a)) (Z (σ t) (M0 b))) := by
      funext t
      simp only [zeroSelfDeficit,ne,ite_false]
    have L := rate a b
    change RealConverges (fun t=>s (σ t)*s (σ t)*zeroSelfDeficit (fun l=>Z (σ t) (M0 l)) K a b*
      γ t b/γ t a) 0 at L
    rw [show (fun t=>s (σ t)*s (σ t)*zeroSelfDeficit (fun l=>Z (σ t) (M0 l)) K a b*γ t b/γ t a)=_
      from by funext t;rw [congrFun F t]] at L
    exact L
  exact ⟨EI,EW,ext,mg,mi,sep,⟨⟨σ,strict,γ,γp,γm,rate,pr,g,gp,small,sr,
    (fun a b ne=>Or.inr (history a b ne)),Cal,CL,room⟩⟩⟩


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
