import AWGNFourteenthLowVariableSimplexLabelsSevenResidual
import AWGNHistoricalCenteredGuardFamilyFullTerminalSeven
import AWGNPureTripleSimplexPhysicalCalibrated
import AWGNNestedSharpFromActualRate
import AWGNIndependentOrthogonalCons
import AWGNTwoPreparedCompactDimTargets
import AWGNTwoMacroSubtargetWitness
import AWGNIndependentTwoBeforeTails
import AWGNThreeSimplexRankOneDoubleClosedFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 38000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_triple_with_retained_terminal_seven {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (I : Fin 3→Fin B.q) (Ii : Function.Injective I) (Iz : ∀ i,(P.cov (I i)).pk.weight=0)
    (c : Fin 3→R) (cp : ∀ i,0<c i) (cz : coordinates (fun i=>(P.cov (I i)).pk.val) c=(fun _=>0))
    (l : Fin B.q) (li : ∀ a,l≠I a)
    (rank : ((B.k (I 0)+B.k (I 1))+B.k (I 2))+B.k l=4)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+1)) ∨ OneMacroTerminalSevenResidual base Z B.F (f+1) := by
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
  let w0 := fun t l=>compactSiteWeight (fun _ : Fin 1=>Q t l) 0
  have pm a b (ne : a≠b) : dot (W a) (W b)≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Q t (I a)) (fun t=>Q t (I b))
      (fun t=>w0 t (I a)) (fun t=>w0 t (I b)) K 0 0 (W a) (W b)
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
      (fun t=>w0 t (I a)) (fun _=>1) K 0 1 (W a) (y b)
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
  obtain ⟨J,α,αp,αm,αrate,αprobe,g,Cal,gp0,small,sr,room,cl⟩ := pure_triple_simplex_physical_calibrated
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
  let τ := fun t=>t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let L := fun (u : Nat→R) (a : R) (H : RealConverges u a)=>limit_along_strict_steps u a H τ ts
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ ts P.frame
  let Wτ := fun t=>P.W (τ t)
  let Zτ := fun t=>Z (τ t)
  let sτ := fun t=>s (τ t)
  obtain ⟨_,o,loc,po,oi,co,_,oh⟩ := selected_union_owner_frame Wτ fr.2.2.2.2.2.2.2.1 P.o M
    (fun u : Fin 0=>Fin.elim0 u) (fun u=>Fin.elim0 u)
  obtain ⟨σ,ss,Ω,x,wL,xL,xGlobal,xM,xW,xE,pol,PB,eq⟩ :=
    compact_prepared_merge_without_opponent Wτ P.W0 (fun i j=>L _ _ (P.WL i j)) Zτ P.o good sτ K P.H P.Q P.S P.G
      (fun t=>sp (τ t)) fr M Mm (fun _ _ h=>Mi h) o loc oi po co oh α αp αm αrate
      E v ω αprobe (fun D h=>L _ _ (P.iw D h)) (fun D h a=>L _ _ (P.iv D h a))
  let ρ := fun t=>τ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences τ σ ts ss
  let Lρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rs
  let pr := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (PB.p u)) (PB.hp t)
    (coordinates (fun u=>Z (ρ t) (M u)) (α (σ t)))
  let pr' := fun t=>orthogonalResidual (fun u=>Wτ (σ t) (o u)) (oh (σ t))
    (coordinates (fun u=>Zτ (σ t) (M u)) (α (σ t)))
  have PrE : pr=pr' := funext eq
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0
  have wp : RealConverges w Ω := by dsimp only [w];rw [PrE];exact wL
  have xp l : RealConverges (fun t=>w t*pr t l) (x l) := by dsimp only [w];rw [PrE];exact xL l
  let A4 := B.A l
  have md a b : A4 a≠M b := by
    refine Fin.addCases (motive:=fun b=>A4 a≠M b) ?_ ?_ b
    · intro b
      refine Fin.addCases (motive:=fun b=>A4 a≠M (Fin.castAdd (B.k k+1) b)) ?_ ?_ b
      · intro b;simpa only [M,entryJoin3_left] using B.dis l i (li 0) a b
      · intro b;simpa only [M,entryJoin3_middle] using B.dis l j (li 1) a b
    · intro b;simpa only [M,entryJoin3_right] using B.dis l k (li 2) a b
  let tail4 := fun a : Fin (B.k l)=>v (A4 a.succ)
  have t4x a : dot (tail4 a) x=0 :=
    positive_dependency_polar_is_orthogonal (fun a=>v (A4 a)) (B.l l) (B.lp l) (B.lz l) x
      (fun a=>pol _ (B.am l a) (md a) (B.az l a)) a.succ
  have geom4 := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k l)=>⟨l,a.succ⟩) id (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
  have t4W u a : dot (P.W0 u) (tail4 a)=0 := geo.2.1 _ (B.am l a.succ) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am l a.succ)) u
  have t4y a b : dot (tail4 a) (y b)=0 := by
    simpa only [tail4,A4,Fin.addCases_right] using geom4.2.1 a (Fin.natAdd B.q b)
  have t4M a b : dot (tail4 a) (p b).val=0 := by
    simpa only [tail4,A4,Fin.addCases_left] using geom4.2.1 a (Fin.castAdd f b)
  have t4tail a b : dot (tails a) (tail4 b)=0 := by
    refine Fin.addCases (motive:=fun a=>dot (tails a) (tail4 b)=0) ?_ ?_ a
    · intro a
      refine Fin.addCases (motive:=fun a=>dot (tails (Fin.castAdd (B.k k) a)) (tail4 b)=0) ?_ ?_ a
      · intro a;simpa only [tails,entryJoin3_left] using B.ao i l (Ne.symm (li 0)) a.succ b.succ
      · intro a;simpa only [tails,entryJoin3_middle] using B.ao j l (Ne.symm (li 1)) a.succ b.succ
    · intro a;simpa only [tails,entryJoin3_right] using B.ao k l (Ne.symm (li 2)) a.succ b.succ
  have Et4 a b : dot (E a) (tail4 b)=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (tail4 b)=0)
      ((dot_comm _ _).trans (t4M b j)) (Fin.cases (motive:=fun a=>dot (E a.succ) (tail4 b)=0)
        ((dot_comm _ _).trans (t4M b k)) (fun a=>t4tail a b)) a
  have pM a : dot (W a) (p l).val≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Q t (I a)) (fun t=>Q t l)
      (fun t=>w0 t (I a)) (fun t=>w0 t l) K 0 (p l).weight (W a) (p l).val
      (covering_simplex_relative_cross (p (I a)) (p l) (B.am l) (B.dis l (I a) (li a)) P.frame.2.1)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (Iz a ▸ (p (I a)).weightL) (p l).weightL (by rw [AwgnFieldToolkit.zero_mul])
      (p (I a)).valL (p l).valL
  have pZ a : dot (W a) (p l).val=0 := positive_dependency_polar_is_orthogonal W c cp cz (p l).val pM a
  have pE a : dot (E a) (p l).val=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (p l).val=0) (pZ 1)
      (Fin.cases (motive:=fun a=>dot (E a.succ) (p l).val=0) (pZ 2) (fun a=>tMacro a l)) a
  let G := joinVectors P.W0 E
  let Head := joinVectors G tail4
  have GI : CoordinateIndependent G := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 EI En
  have HI : CoordinateIndependent Head := AwgnFieldProjection.independent_orthogonal_join _ _ GI (B.tail_independent l)
    (fun a b=>Fin.addCases (motive:=fun a=>dot (G a) (tail4 b)=0)
      (fun a=>by simpa only [G,joinVectors,Fin.addCases_left] using t4W a b)
      (fun a=>by simpa only [G,joinVectors,Fin.addCases_right] using Et4 a b) a)
  have spr (z : Fin (n+7)→R) (w : ∀ a,dot (P.W0 a) z=0) (eZ : ∀ a,dot (E a) z=0)
      (tail : ∀ a,dot (tail4 a) z=0) (a : Fin ((n+(e+1+1))+B.k l)) : dot (Head a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (Head a) z=0)
      (fun a=>by simpa only [Head,joinVectors,Fin.addCases_left] using
        (Fin.addCases (motive:=fun a=>dot (G a) z=0)
          (fun a=>by simpa only [G,joinVectors,Fin.addCases_left] using w a)
          (fun a=>by simpa only [G,joinVectors,Fin.addCases_right] using eZ a) a))
      (fun a=>by simpa only [Head,joinVectors,Fin.addCases_right] using tail a) a
  let pc := (p l).rebase ρ rs
  let QC := pc.asPrepared (fun t=>sp (ρ t))
  have dim : ((n+(e+1+1))+B.k l)+1=n+7 := by dsimp [e,i,j,k];omega
  have res := two_prepared_compact_dim_targets dim Head HI (fun t=>P.W (ρ t)) (fun t=>Z (ρ t)) P.o good
    (fun t=>s (ρ t)) K P.S (fun t=>sp (ρ t)) M A4 B.F (B.am l) B.fm
    md Fd (fun i=>B.fa i l) (fun t=>α (σ t)) pc.α (fun t u=>le_of_lt (pc.ap t u)) pc.am PB QC
    x (p l).val y Ω (p l).weight
    (spr _ xW xE t4x) (spr _ (p l).Wval pE (fun a=>t4M a l))
    (fun a u=>spr _ (fun b=>geo.2.2 _ (B.fm u) _ (yl u) b) (fun b=>Ey b u) (fun b=>t4y b u) a)
    xM (p l).mass
    (fun t i j ne=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (ρ t) _ _ (B.fm i) (B.fm j) (fun h=>ne (B.fi h)))
    wp pc.weightL xp pc.valL (fun u j=>Lρ _ _ (yl u j))
  rcases res with goodE|⟨wz,depW,depI⟩
  · exact Or.inl ⟨⟨ρ,rs,_,_,M,A4,by omega,by omega,Mm,B.am l,md,Fd,(fun i=>B.fa i l),
      (fun t=>α (σ t)),pc.α,(fun t u=>le_of_lt (αp (σ t) u)),(fun t u=>le_of_lt (pc.ap t u)),
      (fun t=>αm (σ t)),pc.am,(by simpa only [show 2+f-1=f+1 by omega] using goodE)⟩⟩
  · have qz : (p l).weight=0 := depW
    let UA := fun t=>coordinates (fun u=>Z (ρ t) (M u)) (α (σ t))
    let UB := fun t=>coordinates (fun u=>Z (ρ t) (A4 u)) (pc.α t)
    let qr := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (QC.p u)) (QC.hp t) (UB t)
    let qb := fun t=>compactSiteWeight (fun _ : Fin 1=>qr t) 0
    have score := two_prepared_blocks_relative_score (fun t=>P.W (ρ t)) (fun t=>Z (ρ t)) P.o good
      (fun t=>s (ρ t)) (fun t=>sp (ρ t)) K P.S M A4 (B.am l) md
      (fun t=>α (σ t)) pc.α (fun t u=>le_of_lt (pc.ap t u)) pc.am PB QC
    have neg : dot x (p l).val≤0 := normalized_relative_pair_score_nonpositive _ pr qr w qb K 0 0 x (p l).val score
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (wz ▸ wp) (qz ▸ pc.weightL) (by rw [AwgnFieldToolkit.zero_mul]) xp pc.valL
    have xn : ∃ a,x a≠0 := by
      apply Classical.byContradiction
      intro no
      have z : x=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun h=>no ⟨a,h⟩))
      rw [wz,z] at xM
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at xM
      grind only
    have qn := physical_covering_val_nonzero_of_weight_zero (p l) qz
    obtain ⟨β,βp,balance⟩ := dependent_nonzero_nonacute_pair_opposed x (p l).val xn qn neg depI
    have opp : x=(fun j=> -(β*(p l).val j)) := funext (fun j=>awgn_add_eq_zero_negative _ _ (balance j))
    have QY u : dot (p l).val (y u)=0 := by
      have RQ := normalized_relative_pair_score_nonpositive _ qr (fun t=>Z (ρ t) (B.F u)) qb (fun _=>1)
        K 0 1 (p l).val (y u) (QC.external_relative _ (B.fm u) (fun a=>B.fa u l a))
        (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
        (qz ▸ pc.weightL) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) pc.valL
        (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using Lρ _ _ (yl u j))
      have RX := normalized_relative_pair_score_nonpositive _ pr (fun t=>Z (ρ t) (B.F u)) w (fun _=>1)
        K 0 1 x (y u) (PB.external_relative _ (B.fm u) (Fd u))
        (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
        (wz ▸ wp) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) xp
        (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using Lρ _ _ (yl u j))
      rw [opp,show (fun j=> -(β*(p l).val j))=(fun j=>(-β)*(p l).val j) by funext j;grind only,
        dot_comm, dot_scale_right_real, dot_comm (y u)] at RX
      apply Classical.byContradiction
      intro hz
      have neg' : dot (p l).val (y u)<0 := by grind only
      have p := AwgnFieldToolkit.mul_pos (show 0< -β * (-1) by grind only) (show 0< -(dot (p l).val (y u)) by grind only)
      grind only
    have hist (a b : Fin (((B.k i+1)+(B.k j+1))+(B.k k+1))) (ab : a≠b) :
        NestedDirectedSharpGauges (fun t=>s (τ t)) (fun t=>α t a) (fun t=>α t b)
          (fun t=>K-dot (Z (τ t) (M a)) (Z (τ t) (M b))) := by
      apply directed_sharp_gauges_of_exact_rate _ _ _ _ (fun t=>sp (τ t)) (fun t=>αp t a) (fun t=>αp t b)
      simpa only [zeroSelfDeficit,ab,ite_false] using αrate a b
    let act : ActivatedSimplexGuards P.W Z P.o good s K P.H P.Q P.S P.G P.frame M E :=
      ⟨τ,ts,α,αp,αm,αrate,αprobe,g,gp0,small,sr,(fun a b ne=>Or.inr (hist a b ne)),Cal,cl,room⟩
    have xg (j : Fin (n+7)) :
        RealConverges (fun t=>w t*orthogonalResidual (P.W (ρ t)) (P.frame.2.2.2.2.2.2.2.1 (ρ t)) (UA t) j) (x j) := by
      dsimp only [w];rw [PrE]
      exact xGlobal j
    let OP : HistoricalCompactOn act P.W0 ω v σ := ⟨Ω,x,PB,wp,xp,xg,xM,xW,xE,pol⟩
    obtain ⟨R4⟩ := (P.cov l).centered P.WL P.frame (B.am l) qz (B.lp l) (B.lm l) (B.lz l) (fun a=>P.iv _ (B.am l a))
    let V := joinVectors E tail4
    have VI : CoordinateIndependent V := AwgnFieldProjection.independent_orthogonal_join _ _ EI (B.tail_independent l) Et4
    have pP : 0<dot (p l).val (p l).val := by
      obtain ⟨j,nj⟩ := qn
      have h := AwgnFieldProjection.dot_self_nonneg (p l).val
      apply Classical.byContradiction
      intro n
      exact nj (AwgnFieldProjection.dot_self_eq_zero _ (by grind only) j)
    have II : CoordinateIndependent (Fin.cases (p l).val V) := independent_orthogonal_cons _ _ pP VI
      (fun a=>Fin.addCases (motive:=fun a=>dot (p l).val (V a)=0)
        (fun a=>by simpa only [V,joinVectors,Fin.addCases_left] using (dot_comm _ _).trans (pE a))
        (fun a=>by simpa only [V,joinVectors,Fin.addCases_right] using (dot_comm _ _).trans (t4M a l)) a)
    let empty : Fin 0→CentroidBlock m := fun a=>Fin.elim0 a
    let emptyR : Fin 0→R := fun a=>Fin.elim0 a
    have same (a : Fin ((e+1+1+B.k l)+1)) :
        joinVectors (Fin.cases (p l).val V) (fun k=>v (empty k)) a=Fin.cases (p l).val V a := by
      exact Fin.addCases (motive:=fun a=>joinVectors (Fin.cases (p l).val V) (fun k=>v (empty k)) a=Fin.cases (p l).val V a)
        (fun _=>Fin.addCases_left _) (fun i=>Fin.elim0 i) a
    have nr (u : Fin (n+7)→R) (qU : dot u (p l).val=0)
        (eU : ∀ a,dot u (E a)=0) (tU : ∀ a,dot u (tail4 a)=0) (a : Fin ((e+1+1+B.k l)+1)) :
        dot u (joinVectors (Fin.cases (p l).val V) (fun k=>v (empty k)) a)=0 := by
      rw [same a]
      exact Fin.cases (motive:=fun a=>dot u (Fin.cases (p l).val V a)=0) qU
        (fun a=>Fin.addCases (motive:=fun a=>dot u (V a)=0)
          (fun a=>by simpa only [V,joinVectors,Fin.addCases_left] using eU a)
          (fun a=>by simpa only [V,joinVectors,Fin.addCases_right] using tU a) a) a
    apply Or.inr
    exact historical_centered_head_guard_family_full_terminal_seven_height_eight act σ ss OP (p l) R4
      (fun a=>a.succ) (fun _=>rfl) Mm (B.am l) Mi (B.ai l) (fun a b=>Ne.symm (md b a)) empty
      (fun a=>Fin.elim0 a) (fun a=>Fin.elim0 a) (fun a=>Fin.elim0 a) (fun a=>Fin.elim0 a)
      (fun a=>Fin.elim0 a) 0 0 K0 sp P.WL P.iw P.iv β emptyR βp (fun a=>Fin.elim0 a) wz qz
      (by simpa only [coordinates,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] using opp)
      xn ((funext same).symm ▸ II)
      (fun u=>nr _ ((p l).Wval u) (En u) (t4W u)) (by dsimp [e,i,j,k];omega) B.F B.fm Fd (fun a=>B.fa a l)
      (fun _ a=>Fin.elim0 a) y yl
      (fun a u=>(dot_comm _ _).trans (nr _ ((dot_comm _ _).trans (QY u)) (fun a=>(dot_comm _ _).trans (Ey a u))
        (fun a=>(dot_comm _ _).trans (t4y a u)) a))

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
