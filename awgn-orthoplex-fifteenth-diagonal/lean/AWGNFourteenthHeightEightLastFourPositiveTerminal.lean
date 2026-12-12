import AWGNFourteenthLastFourPositiveTerminalSevenResidual
import AWGNFourteenthTwoGuardPredicates
import AWGNPreparedSingleMergeNoGuardsSevenResidual
import AWGNDualSimplexTwoSingletonsPhysicalReady
import AWGNIndependentThreeBeforeTails

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 48000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.height_eight_four_positive_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (hq : B.q=2) (hb : B.b=2) (hh : h=8)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j : Fin B.q) (ij : i≠j) (d e : Fin B.b) (de : d≠e)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r u w : R) (rp : 0<r) (up : 0<u) (wp : 0<w)
    (rel : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a+u*v (B.D d) a+w*v (B.D e) a=0)
    (VI : CoordinateIndependent (Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d)) (fun _ : Fin 1=>v (B.D e)))))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    OneMacroTerminalSevenResidual base Z B.F (f+1) := by
  classical
  let p := fun l=>(P.cov l).pk
  let X := B.A i
  let Y := B.A j
  let D := B.D d
  let E := B.D e
  let good := fun D=>D∈base
  let a := B.k i+B.k j
  let tails : Fin a→Fin (n+7)→R := joinVectors (fun u : Fin (B.k i)=>v (X u.succ)) (fun u : Fin (B.k j)=>v (Y u.succ))
  let pick : Fin a→Sigma (fun u : Fin B.q=>Fin (B.k u+1)) := Fin.addCases
    (motive:=fun _=>Sigma (fun u : Fin B.q=>Fin (B.k u+1))) (fun u=>⟨i,u.succ⟩) (fun u=>⟨j,u.succ⟩)
  let H : Fin (a+1+1+1)→Fin (n+7)→R := Fin.cases (p j).val (Fin.cases (v D) (Fin.cases (v E) tails))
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
  have HI : CoordinateIndependent H := independent_three_then_tail (p j).val (v D) (v E) tails VI
    (AwgnFieldProjection.independent_orthogonal_join _ _ (B.tail_independent i) (B.tail_independent j)
      (fun a b=>B.ao i j ij a.succ b.succ))
    (fun l=>by rw [dot_comm,matchT];simpa only [Fin.addCases_left] using geom.2.1 l (Fin.castAdd f j))
    (fun l=>by rw [dot_comm,matchT];exact B.ed (pick l).1 (pick l).2 d)
    (fun l=>by rw [dot_comm,matchT];exact B.ed (pick l).1 (pick l).2 e)
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have wn C (cm : C∈base) l : dot (P.W0 l) (v C)=0 := geo.2.1 _ cm _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ cm) l
  have HW l a : dot (P.W0 l) (H a)=0 :=
    Fin.cases (motive:=fun a=>dot (P.W0 l) (H a)=0) ((p j).Wval l)
      (Fin.cases (motive:=fun a=>dot (P.W0 l) (H a.succ)=0) (wn D (B.dm d) l)
        (Fin.cases (motive:=fun a=>dot (P.W0 l) (H a.succ.succ)=0) (wn E (B.dm e) l)
          (fun a=>by change dot (P.W0 l) (tails a)=0;rw [matchT];exact wn _ (B.am (pick a).1 (pick a).2) l))) a
  let g := fun t d=>compactSiteWeight (fun _ : Fin 1=>Z t (B.D d)) 0
  have gz d : RealConverges (fun t=>g t d) 0 := B.dz d ▸ P.iw _ (B.dm d)
  have gy d l : dot (v (B.D d)) (y l)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z t (B.D d)) (fun t=>Z t (B.F l)) (fun t=>g t d) _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) (gz d) (P.iv _ (B.dm d)) (yl l)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.dm d) (B.fm l) (B.df d l))
  have my a (az : (p a).weight=0) l : dot (p a).val (y l)≤0 := by
    let U := fun t=>coordinates (fun u=>Z t (B.A a u)) ((p a).α t)
    let Q := fun t=>orthogonalResidual (fun u=>P.W t ((p a).p u)) ((p a).h t) (U t)
    let w := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
    exact normalized_relative_pair_score_nonpositive _ Q (fun t=>Z t (B.F l)) w (fun _=>1) K 0 1
      (p a).val (y l) (covering_simplex_external_relative (p a) _ (B.fm l) (B.fa l a))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only) (az ▸ (p a).weightL) (limit_const 1)
      (by rw [AwgnFieldToolkit.zero_mul]) (p a).valL (fun b=>by simpa only [Lean.Grind.Semiring.one_mul] using yl l b)
  let L : Fin 4→Fin (n+7)→R := Fin.cases (p i).val
    (Fin.cases (p j).val (Fin.cases (v D) (fun _ : Fin 1=>v E)))
  let c : Fin 4→R := Fin.cases 1 (Fin.cases r (Fin.cases u (fun _ : Fin 1=>w)))
  have cPos b : 0<c b := Fin.cases (motive:=fun b=>0<c b) (by change (0:R)<1;grind only)
    (Fin.cases (motive:=fun b=>0<c b.succ) rp (Fin.cases (motive:=fun b=>0<c b.succ.succ) up (fun _=>wp))) b
  have z : coordinates L c=(fun _=>0) := by
    funext d
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    change 1*(p i).val d+(r*(p j).val d+(u*v D d+w*v E d))=0
    have A := rel d
    grind only
  have pol b l : dot (L b) (y l)≤0 :=
    Fin.cases (motive:=fun b=>dot (L b) (y l)≤0) (my i iz l)
      (Fin.cases (motive:=fun b=>dot (L b.succ) (y l)≤0) (my j jz l)
        (Fin.cases (motive:=fun b=>dot (L b.succ.succ) (y l)≤0) (gy d l) (fun _=>gy e l))) b
  have ort b l : dot (L b) (y l)=0 := positive_dependency_polar_is_orthogonal L c cPos z (y l) (fun b=>pol b l) b
  have HY a l : dot (H a) (y l)=0 :=
    Fin.cases (motive:=fun a=>dot (H a) (y l)=0) (ort 1 l)
      (Fin.cases (motive:=fun a=>dot (H a.succ) (y l)=0) (ort 2 l)
        (Fin.cases (motive:=fun a=>dot (H a.succ.succ) (y l)=0) (ort 3 l) (fun a=>by
          change dot (tails a) (y l)=0
          rw [matchT]
          simpa only [Fin.addCases_right] using geom.2.1 a (Fin.natAdd B.q l)))) a
  obtain ⟨RA⟩ := (P.cov i).centered P.WL P.frame (B.am i) iz (B.lp i) (B.lm i) (B.lz i) (fun l=>P.iv _ (B.am i l))
  obtain ⟨RB⟩ := (P.cov j).centered P.WL P.frame (B.am j) jz (B.lp j) (B.lm j) (B.lz j) (fun l=>P.iv _ (B.am j l))
  obtain ⟨J,α,αp,αm,αrate,αprobe⟩ := dual_simplex_two_singletons_physical_ready P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G
    K0 P.frame X Y D E (B.am i) (B.am j) (B.dm d) (B.dm e) (B.ai i) (B.ai j)
    (B.dis j i (Ne.symm ij)) (B.da d i) (B.da d j) (B.da e i) (B.da e j) (fun h=>de (B.di h))
    v (p i) (p j) RA RB iz jz r u w rp up wp rel HI (gz d) (P.iv _ (B.dm d)) (gz e) (P.iv _ (B.dm e))
  let T : Fin 2→CentroidBlock m := Fin.addCases (m:=1) (n:=1) (motive:=fun _=>CentroidBlock m) (fun _=>D) (fun _=>E)
  let M := entryJoin3 X Y T
  have XYi : Function.Injective (Fin.addCases (motive:=fun _=>CentroidBlock m) X Y) :=
    fin_join_injective_disjoint X Y (B.ai i) (B.ai j) (B.dis i j ij)
  have Ti : Function.Injective T := fin_join_injective_disjoint _ _ (fun _ _ _=>Subsingleton.elim _ _)
    (fun _ _ _=>Subsingleton.elim _ _) (fun _ _ h=>de (B.di h))
  have guardsVs (a : Fin B.b) l : Fin.addCases (motive:=fun _=>CentroidBlock m) X Y l≠B.D a :=
    Fin.addCases (motive:=fun l=>Fin.addCases (motive:=fun _=>CentroidBlock m) X Y l≠B.D a)
      (fun u=>by simpa only [Fin.addCases_left] using Ne.symm (B.da a i u))
      (fun u=>by simpa only [Fin.addCases_right] using Ne.symm (B.da a j u)) l
  have Mi : Function.Injective M := fin_join_injective_disjoint _ _ XYi Ti (fun l z=>
    Fin.addCases (m:=1) (n:=1) (motive:=fun z=>Fin.addCases (motive:=fun _=>CentroidBlock m) X Y l≠T z)
      (fun a=>by simpa only [T,Fin.addCases_left] using guardsVs d l)
      (fun a=>by simpa only [T,Fin.addCases_right] using guardsVs e l) z)
  have Mm z : M z∈base := by
    refine Fin.addCases (motive:=fun z=>M z∈base) ?_ ?_ z
    · intro z
      refine Fin.addCases (motive:=fun z=>M (Fin.castAdd 2 z)∈base) ?_ ?_ z
      · intro z;simpa only [M,entryJoin3_left] using B.am i z
      · intro z;simpa only [M,entryJoin3_middle] using B.am j z
    · intro z
      simp only [M,entryJoin3_right]
      exact Fin.addCases (m:=1) (n:=1) (motive:=fun z=>T z∈base)
        (fun a=>by simpa only [T,Fin.addCases_left] using B.dm d)
        (fun a=>by simpa only [T,Fin.addCases_right] using B.dm e) z
  have Fd l z : B.F l≠M z := by
    refine Fin.addCases (motive:=fun z=>B.F l≠M z) ?_ ?_ z
    · intro z
      refine Fin.addCases (motive:=fun z=>B.F l≠M (Fin.castAdd 2 z)) ?_ ?_ z
      · intro z;simpa only [M,entryJoin3_left] using B.fa l i z
      · intro z;simpa only [M,entryJoin3_middle] using B.fa l j z
    · intro z
      simp only [M,entryJoin3_right]
      exact Fin.addCases (m:=1) (n:=1) (motive:=fun z=>B.F l≠T z)
        (fun a=>by simpa only [T,Fin.addCases_left] using Ne.symm (B.df d l))
        (fun a=>by simpa only [T,Fin.addCases_right] using Ne.symm (B.df e l)) z
  let τ := fun t=>t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let LL := fun (u : Nat→R) (a : R) (H : RealConverges u a)=>limit_along_strict_steps u a H τ ts
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ ts P.frame
  have sum := B.two_tail_count hq i j ij
  have ct := B.height_count
  have dim : (a+1+1+1)+0=7 := by dsimp [a];omega
  have res := prepared_single_merge_no_guards_terminalSevenResidual fr ω v B.F y M (by omega) Mm Mi B.fm Fd
    (fun i j=>LL _ _ (yl i j)) H HI HW HY dim (fun i j=>LL _ _ (P.WL i j)) (fun t=>sp (τ t))
    (fun D h=>LL _ _ (P.iw D h)) (fun D h j=>LL _ _ (P.iv D h j)) α αp αm αrate αprobe
  have key : (1+f)-0=f+1 := by omega
  rw [key] at res
  rcases res with ⟨⟨out⟩⟩|⟨δ,ds,score⟩
  · exact Or.inl ⟨⟨fun t=>τ (out.σ t),strict_steps_compose_sequences τ out.σ ts out.ss,
      out.a,out.A,out.apos,out.ag,out.fa,out.θ,out.tp,out.tm,out.score⟩⟩
  · exact Or.inr ⟨fun t=>τ (δ t),strict_steps_compose_sequences τ δ ts ds,score⟩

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
