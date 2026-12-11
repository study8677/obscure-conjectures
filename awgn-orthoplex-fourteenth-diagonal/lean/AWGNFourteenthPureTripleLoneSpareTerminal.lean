import AWGNPureTripleSimplexPhysicalCalibrated
import AWGNHistoryPreparedSingleSpareTerminalSevenResidual
import AWGNFourteenthLowVariableSimplexLabelsSevenResidual
import AWGNTripleSimplexPhysicalReady
import AWGNIndependentTwoBeforeTails
import AWGNPreparedSingleMergeNoGuardsSevenResidual
import AWGNThreeSimplexRankOneDoubleClosedFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 38000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_pure_triple_with_lone_spare_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (I : Fin 3→Fin B.q) (Ii : Function.Injective I) (Iz : ∀ i,(P.cov (I i)).pk.weight=0)
    (c : Fin 3→R) (cp : ∀ i,0<c i) (cz : coordinates (fun i=>(P.cov (I i)).pk.val) c=(fun _=>0))
    (rank : (B.k (I 0)+B.k (I 1))+B.k (I 2)=3)
    (g : Fin B.b)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    OneMacroTerminalSevenResidual base Z B.F f := by
  classical
  let i := I 0
  let j := I 1
  let k := I 2
  have ij : i≠j := fun e=>(by decide : (0:Fin 3)≠1) (Ii e)
  have ik : i≠k := fun e=>(by decide : (0:Fin 3)≠2) (Ii e)
  have jk : j≠k := fun e=>(by decide : (1:Fin 3)≠2) (Ii e)
  let p := fun i=>(P.cov i).pk
  let W := fun u=>(p (I u)).val
  let good := fun D=>D∈base
  let A := B.A i
  let C := B.A j
  let D := B.A k
  let e := (B.k i+B.k j)+B.k k
  let tails : Fin e→Fin (n+7)→R := entryJoin3 (fun u : Fin (B.k i)=>v (A u.succ))
    (fun u : Fin (B.k j)=>v (C u.succ)) (fun u : Fin (B.k k)=>v (D u.succ))
  let pick : Fin e→Sigma (fun u : Fin B.q=>Fin (B.k u+1)) :=
    entryJoin3 (fun u : Fin (B.k i)=>⟨i,u.succ⟩) (fun u : Fin (B.k j)=>⟨j,u.succ⟩) (fun u : Fin (B.k k)=>⟨k,u.succ⟩)
  let E : Fin (e+1+1)→Fin (n+7)→R := Fin.cases (p j).val (Fin.cases (p k).val tails)
  have geom := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz pick id
    (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
  have matchTail u : tails u=v (B.A (pick u).1 (pick u).2) := by
    refine Fin.addCases (motive:=fun u=>tails u=v (B.A (pick u).1 (pick u).2)) ?_ ?_ u
    · intro u
      refine Fin.addCases (motive:=fun u=>tails (Fin.castAdd (B.k k) u)=
        v (B.A (pick (Fin.castAdd (B.k k) u)).1 (pick (Fin.castAdd (B.k k) u)).2)) ?_ ?_ u
      · intro u
        rw [show pick (Fin.castAdd (B.k k) (Fin.castAdd (B.k j) u))=⟨i,u.succ⟩ from entryJoin3_left _ _ _ u]
        simp only [tails,entryJoin3_left,A]
      · intro u
        rw [show pick (Fin.castAdd (B.k k) (Fin.natAdd (B.k i) u))=⟨j,u.succ⟩ from entryJoin3_middle _ _ _ u]
        simp only [tails,entryJoin3_middle,C]
    · intro u
      rw [show pick (Fin.natAdd (B.k i+B.k j) u)=⟨k,u.succ⟩ from entryJoin3_right _ _ _ u]
      simp only [tails,entryJoin3_right,D]
  have tMacro u l : dot (tails u) (p l).val=0 := by
    rw [matchTail]
    simpa only [Fin.addCases_left] using geom.2.1 u (Fin.castAdd f l)
  have ty u l : dot (tails u) (y l)=0 := by
    rw [matchTail]
    simpa only [Fin.addCases_right] using geom.2.1 u (Fin.natAdd B.q l)
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have wt u l : dot (P.W0 u) (tails l)=0 := by
    rw [matchTail]
    exact geo.2.1 _ (B.am (pick l).1 (pick l).2) _ _
      (fun _=>le_of_lt (compact_weight_positive _ _))
      (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am (pick l).1 (pick l).2)) u
  have tInd : CoordinateIndependent tails := AwgnFieldProjection.independent_orthogonal_join _ _
    (AwgnFieldProjection.independent_orthogonal_join _ _ (B.tail_independent i) (B.tail_independent j)
      (fun a b=>B.ao i j ij a.succ b.succ)) (B.tail_independent k) (fun a b=>
      Fin.addCases (motive:=fun a=>dot (joinVectors (fun u : Fin (B.k i)=>v (A u.succ))
        (fun u : Fin (B.k j)=>v (C u.succ)) a) (v (D b.succ))=0)
        (fun a=>by simpa only [joinVectors,Fin.addCases_left] using B.ao i k ik a.succ b.succ)
        (fun a=>by simpa only [joinVectors,Fin.addCases_right] using B.ao j k jk a.succ b.succ) a)
  let r := c 1/c 0
  let q := c 2/c 0
  have rp := (dual_positive_quantities_nonzero _ _ (cp 1) (cp 0)).2.2.2
  have qp := (dual_positive_quantities_nonzero _ _ (cp 2) (cp 0)).2.2.2
  have rel a : (p i).val a+r*(p j).val a+q*(p k).val a=0 := by
    have Z := congrFun cz a
    change finSum (fun u : Fin 3=>c u*W u a)=0 at Z
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at Z
    change c 0*(p i).val a+(c 1*(p j).val a+(c 2*(p k).val a))=0 at Z
    have n : c 0≠0 := by have H:=cp 0;grind only
    have E := AwgnFieldToolkit.div_mul_cancel (a:=c 1) n
    have H := AwgnFieldToolkit.div_mul_cancel (a:=c 2) n
    have J := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) n
    change r*c 0=c 1 at E
    change q*c 0=c 2 at H
    have F : ((p i).val a+r*(p j).val a+q*(p k).val a)*c 0=0 := by grind only
    have L := congrArg (fun a:R=>a*(1/c 0)) F
    grind only
  let U := fun t l=>coordinates (fun u=>Z t (B.A l u)) ((p l).α t)
  let Q := fun t l=>orthogonalResidual (fun u=>P.W t ((p l).p u)) ((p l).h t) (U t l)
  let w := fun t l=>compactSiteWeight (fun _ : Fin 1=>Q t l) 0
  have pm a b (ne : a≠b) : dot (W a) (W b)≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Q t (I a)) (fun t=>Q t (I b))
      (fun t=>w t (I a)) (fun t=>w t (I b)) K 0 0 (W a) (W b)
      (covering_simplex_relative_cross (p (I a)) (p (I b)) (B.am (I b)) (B.dis (I b) (I a) (fun e=>ne (Ii e.symm))) P.frame.2.1)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (Iz a ▸ (p (I a)).weightL) (Iz b ▸ (p (I b)).weightL) (by rw [AwgnFieldToolkit.zero_mul])
      (p (I a)).valL (p (I b)).valL
  have nzz l : ∃ u,W l u≠0 := physical_covering_val_nonzero_of_weight_zero (p (I l)) (Iz l)
  have pp : CoordinateIndependent (Fin.cases (p j).val (fun _ : Fin 1=>(p k).val)) :=
    positive_nonacute_triple_independent_pair (W 0) (W 1) (W 2) (nzz 0) (nzz 1) (nzz 2)
      (pm 1 2 (by decide)) (pm 1 0 (by decide)) (pm 2 0 (by decide)) r q rel
  have EI : CoordinateIndependent E := independent_two_then_tail (p j).val (p k).val tails pp tInd
    (fun u=>(dot_comm _ _).trans (tMacro u j)) (fun u=>(dot_comm _ _).trans (tMacro u k))
  have En a b : dot (P.W0 a) (E b)=0 :=
    Fin.cases (motive:=fun b=>dot (P.W0 a) (E b)=0) ((p j).Wval a)
      (Fin.cases (motive:=fun b=>dot (P.W0 a) (E b.succ)=0) ((p k).Wval a) (wt a)) b
  have Fy a b : dot (W a) (y b)≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Q t (I a)) (fun t=>Z t (B.F b))
      (fun t=>w t (I a)) (fun _=>1) K 0 1 (W a) (y b)
      (covering_simplex_external_relative (p (I a)) _ (B.fm b) (B.fa b (I a)))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
      (Iz a ▸ (p (I a)).weightL) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul])
      (p (I a)).valL (fun a=>by simpa only [Lean.Grind.Semiring.one_mul] using yl b a)
  have Fz a b : dot (W a) (y b)=0 := positive_dependency_polar_is_orthogonal W c cp cz (y b) (fun a=>Fy a b) a
  have Ey a b : dot (E a) (y b)=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (y b)=0) (Fz 1 b)
      (Fin.cases (motive:=fun a=>dot (E a.succ) (y b)=0) (Fz 2 b) (fun a=>ty a b)) a
  obtain ⟨RA⟩ := (P.cov i).centered P.WL P.frame (B.am i) (Iz 0) (B.lp i) (B.lm i) (B.lz i) (fun l=>P.iv _ (B.am i l))
  obtain ⟨RB⟩ := (P.cov j).centered P.WL P.frame (B.am j) (Iz 1) (B.lp j) (B.lm j) (B.lz j) (fun l=>P.iv _ (B.am j l))
  obtain ⟨RC⟩ := (P.cov k).centered P.WL P.frame (B.am k) (Iz 2) (B.lp k) (B.lm k) (B.lz k) (fun l=>P.iv _ (B.am k l))
  obtain ⟨J,α,αp,αm,αrate,αprobe,gauge,Cal,gp,small,sr,cr,cL⟩ := pure_triple_simplex_physical_calibrated
    P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G K0 P.frame A C D (B.am i) (B.am j) (B.am k)
    (B.ai i) (B.ai j) (B.ai k) (B.dis j i (Ne.symm ij)) (B.dis k i (Ne.symm ik)) (B.dis k j (Ne.symm jk))
    v (p i) (p j) (p k) RA RB RC (Iz 0) (Iz 1) (Iz 2) r q rp qp rel EI
  let M := entryJoin3 A C D
  have Mi : Function.Injective M := fin_join_injective_disjoint _ _ (fin_join_injective_disjoint _ _ (B.ai i) (B.ai j)
    (B.dis i j ij)) (B.ai k) (fun a b=>Fin.addCases (motive:=fun a=>Fin.addCases A C a≠D b)
      (fun a=>by simpa only [Fin.addCases_left] using B.dis i k ik a b)
      (fun a=>by simpa only [Fin.addCases_right] using B.dis j k jk a b) a)
  have Mm u : M u∈base := by
    refine Fin.addCases (motive:=fun u=>M u∈base) ?_ ?_ u
    · intro u
      refine Fin.addCases (motive:=fun u=>M (Fin.castAdd (B.k k+1) u)∈base) ?_ ?_ u
      · intro u;simpa only [M,entryJoin3_left] using B.am i u
      · intro u;simpa only [M,entryJoin3_middle] using B.am j u
    · intro u;simpa only [M,entryJoin3_right] using B.am k u
  have Fd l u : B.F l≠M u := by
    refine Fin.addCases (motive:=fun u=>B.F l≠M u) ?_ ?_ u
    · intro u
      refine Fin.addCases (motive:=fun u=>B.F l≠M (Fin.castAdd (B.k k+1) u)) ?_ ?_ u
      · intro u;simpa only [M,entryJoin3_left] using B.fa l i u
      · intro u;simpa only [M,entryJoin3_middle] using B.fa l j u
    · intro u;simpa only [M,entryJoin3_right] using B.fa l k u
  let D0 := B.D g
  let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D0) 0
  have κ0 : RealConverges κ 0 := B.dz g ▸ P.iw _ (B.dm g)
  have pol a : dot (W a) (v D0)≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Q t (I a)) (fun t=>Z t D0)
      (fun t=>w t (I a)) κ K 0 0 (W a) (v D0)
      (covering_simplex_external_relative (p (I a)) _ (B.dm g) (B.da g (I a)))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (Iz a ▸ (p (I a)).weightL) κ0 (by rw [AwgnFieldToolkit.zero_mul])
      (p (I a)).valL (P.iv _ (B.dm g))
  have wz a : dot (W a) (v D0)=0 :=
    positive_dependency_polar_is_orthogonal W c cp cz (v D0) pol a
  have dE a : dot (E a) (v D0)=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (v D0)=0) (wz 1)
      (Fin.cases (motive:=fun a=>dot (E a.succ) (v D0)=0) (wz 2)
        (fun a=>by change dot (tails a) (v D0)=0;rw [matchTail];exact B.ed _ _ _)) a
  have dM a : D0≠M a := Fin.addCases (motive:=fun a=>D0≠M a)
    (Fin.addCases (m:=B.k i+1) (n:=B.k j+1) (motive:=fun a=>D0≠M (Fin.castAdd (B.k k+1) a))
      (fun a=>by simpa only [M,entryJoin3_left] using B.da g i a)
      (fun a=>by simpa only [M,entryJoin3_middle] using B.da g j a))
    (fun a=>by simpa only [M,entryJoin3_right] using B.da g k a) a
  have dp : 0<dot (v D0) (v D0) := by
    have ge := AwgnFieldProjection.dot_self_nonneg (v D0)
    apply Classical.byContradiction
    intro no
    have zz := AwgnFieldProjection.dot_self_eq_zero (v D0) (by grind only)
    let c : Fin B.b→R := fun a=>if a=g then 1 else 0
    have E j : coordinates (fun a=>v (B.D a)) c j=0 := by
      have h : (fun a=>c a*v (B.D a) j)=(fun _=>0) := by
        funext a
        by_cases e : a=g
        · subst a;rw [show v (B.D g) j=0 from zz j,AwgnFieldToolkit.mul_zero]
        · simp only [c,e,ite_false,AwgnFieldToolkit.zero_mul]
      change finSum _=0
      rw [h,AwgnFieldProjection.finSum_zero]
    have X := B.dd c E g
    simp only [c,ite_true] at X
    grind only
  let τ := fun t=>t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  have dim : (e+1+1)+1+1=7 := by change e=3 at rank;omega
  have result := history_prepared_single_spare_terminalSevenResidual (budget:=1) P.W P.W0 P.WL Z P.o s K P.H P.Q P.S P.G P.frame
    P.iw P.iv M (by omega) Mm Mi D0 (B.dm g) dM (B.dz g) B.F B.fm Fd (B.df g)
    E EI En dE (one_row_independent_of_positive _ dp) y yl Ey sp dim τ ts α αp αm αrate αprobe gauge Cal gp small sr cr cL
  simpa only [show (1+f)-1=f by omega] using result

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
