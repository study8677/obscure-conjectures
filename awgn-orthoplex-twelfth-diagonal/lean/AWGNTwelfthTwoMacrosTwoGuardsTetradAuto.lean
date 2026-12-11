import AWGNSimplexFamilyMergedTargetEdgesFiveSixResidual
import AWGNAnyOrthogonalThreeFamilyFullSpanSix
import AWGNStableGroupWitnessFromHead
import AWGNTwelfthTwoGuardPredicates
import AWGNPreparedSingleMergeNoGuardsSixResidual
import AWGNTenthAfterLowOpposedMacrosClosed
import AWGNDualSimplexTwoSingletonsPhysicalReady
import AWGNIndependentThreeBeforeTails

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 48000000 in
theorem TenthLowFamilyLabelsSixResidual.rank_three_two_macros_two_guards_full_tetrad_auto_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j : Fin B.q) (ij : i≠j)
    (rk : B.k i+B.k j=3)
    (d e : Fin B.b) (de : d≠e)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r u w : R) (rp : 0<r) (up : 0<u) (wp : 0<w)
    (rel : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a+u*v (B.D d) a+w*v (B.D e) a=0)
    (VI : CoordinateIndependent (Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d)) (fun _ : Fin 1=>v (B.D e)))))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+6)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    :
    OneMacroTerminalSixResidual base Z B.F (f+1) := by
  classical
  let p := fun l=>(P.cov l).pk
  let X := B.A i
  let Y := B.A j
  let D := B.D d
  let E := B.D e
  let good := fun D=>D∈base
  let a := B.k i+B.k j
  let tails : Fin a→Fin (n+6)→R := joinVectors (fun u : Fin (B.k i)=>v (X u.succ)) (fun u : Fin (B.k j)=>v (Y u.succ))
  let pick : Fin a→Sigma (fun u : Fin B.q=>Fin (B.k u+1)) := Fin.addCases
    (motive:=fun _=>Sigma (fun u : Fin B.q=>Fin (B.k u+1))) (fun u=>⟨i,u.succ⟩) (fun u=>⟨j,u.succ⟩)
  let H : Fin (a+1+1+1)→Fin (n+6)→R := Fin.cases (p j).val (Fin.cases (v D) (Fin.cases (v E) tails))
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
  have dim : a+1+1+1+0=6 := by dsimp [a];omega
  let U := fun t l=>coordinates (fun a=>Z t (B.A l a)) ((p l).α t)
  let Q := fun t l=>orthogonalResidual (fun a=>P.W t ((p l).p a)) ((p l).h t) (U t l)
  let wt := fun t l=>compactSiteWeight (fun _ : Fin 1=>Q t l) 0
  have py l (z : (p l).weight=0) f : dot (p l).val (y f)≤0 :=
    normalized_relative_pair_score_nonpositive _ (fun t=>Q t l) (fun t=>Z t (B.F f)) (fun t=>wt t l) (fun _=>1) K 0 1
      (p l).val (y f) (covering_simplex_external_relative (p l) _ (B.fm f) (B.fa f l))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
      (z ▸ (p l).weightL) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul])
      (p l).valL (fun a=>by simpa only [Lean.Grind.Semiring.one_mul] using yl f a)
  have dy l f : dot (v (B.D l)) (y f)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z t (B.D l)) (fun t=>Z t (B.F f)) (fun t=>g t l) _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) (gz l) (P.iv _ (B.dm l)) (yl f)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.dm l) (B.fm f) (B.df l f))
  let L : Fin 4→Fin (n+6)→R := Fin.cases (p i).val (Fin.cases (p j).val (Fin.cases (v D) (fun _ : Fin 1=>v E)))
  let coeff : Fin 4→R := Fin.cases 1 (Fin.cases r (Fin.cases u (fun _ : Fin 1=>w)))
  have cp l : 0<coeff l := Fin.cases (motive:=fun l=>0<coeff l) (by change (0:R)<1;grind only)
    (Fin.cases (motive:=fun l=>0<coeff l.succ) rp (Fin.cases (motive:=fun l=>0<coeff l.succ.succ) up (fun _=>wp))) l
  have cz : coordinates L coeff=(fun _=>0) := by
    funext a
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    change 1*(p i).val a+(r*(p j).val a+(u*v D a+w*v E a))=0
    have S:=rel a
    grind only
  have lp l f : dot (L l) (y f)≤0 := Fin.cases (motive:=fun l=>dot (L l) (y f)≤0) (py i iz f)
    (Fin.cases (motive:=fun l=>dot (L l.succ) (y f)≤0) (py j jz f)
      (Fin.cases (motive:=fun l=>dot (L l.succ.succ) (y f)≤0) (dy d f) (fun _=>dy e f))) l
  have lt l f : dot (L l) (y f)=0 := positive_dependency_polar_is_orthogonal L coeff cp cz (y f) (fun l=>lp l f) l
  have hy l f : dot (H l) (y f)=0 := Fin.cases (motive:=fun l=>dot (H l) (y f)=0) (lt 1 f)
    (Fin.cases (motive:=fun l=>dot (H l.succ) (y f)=0) (lt 2 f)
      (Fin.cases (motive:=fun l=>dot (H l.succ.succ) (y f)=0) (lt 3 f) (fun l=>by
        change dot (tails l) (y f)=0
        rw [matchT]
        simpa only [Fin.addCases_right] using geom.2.1 l (Fin.natAdd B.q f)))) l
  have yz f : y f=(fun _=>0) := any_orthogonal_three_family_full_span_six dim P.W0 H
    (fun j : Fin 0=>Fin.elim0 j) geo.1 HI (fun _ _ j=>Fin.elim0 j)
    HW (fun _ j=>Fin.elim0 j) (fun _ j=>Fin.elim0 j) (y f)
    (fun l=>geo.2.2 _ (B.fm f) _ (yl f) l) (fun l=>hy l f) (fun j=>Fin.elim0 j)
  have yL u j : RealConverges (fun t=>Z (τ t) (B.F u) j) 0 := by
    rw [←congrFun (yz u) j]
    exact LL _ _ (yl u j)
  have out := prepared_single_merge_no_guards_terminalSixResidual (d:=0) fr ω v B.F (fun _ _=>0) M
    (by omega) Mm Mi B.fm Fd yL H HI HW (fun a _=>AwgnFieldProjection.dot_zero_right (H a))
    dim (fun a b=>LL _ _ (P.WL a b)) (fun t=>sp (τ t))
    (fun D h=>LL _ _ (P.iw D h)) (fun D h j=>LL _ _ (P.iv D h j)) α αp αm αrate αprobe
  rcases out with term|⟨δ,ds,score⟩
  · obtain ⟨term⟩ := term
    exact Or.inl ⟨⟨fun t=>τ (term.σ t),strict_steps_compose_sequences τ term.σ ts term.ss,
      term.a,term.A,term.apos,term.ag,term.fa,term.θ,term.tp,term.tm,
      (by simpa only [Nat.sub_zero,Nat.add_comm 1 f] using term.score)⟩⟩
  · exact Or.inr ⟨fun t=>τ (δ t),strict_steps_compose_sequences τ δ ts ds,
    (by simpa only [Nat.sub_zero,Nat.add_comm 1 f] using score)⟩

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
