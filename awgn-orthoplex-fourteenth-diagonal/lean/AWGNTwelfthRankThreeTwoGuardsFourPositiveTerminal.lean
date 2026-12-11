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
theorem TenthLowFamilyLabelsSixResidual.rank_three_two_guards_four_positive_terminal {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (rk : (B.k i+B.k j)+B.k k=3)
    (d e : Fin B.b) (de : d≠e)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r u w : R) (rp : 0<r) (up : 0<u) (wp : 0<w)
    (rel : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a+u*v (B.D d) a+w*v (B.D e) a=0)
    (VI : CoordinateIndependent (Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d)) (fun _ : Fin 1=>v (B.D e)))))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+6)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (kp : 0<(P.cov k).pk.weight) (kv : (P.cov k).pk.val=(fun _=>0)) (yz : ∀ i,y i=(fun _=>0)) :
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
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
  let C := B.A k
  let T0 := fun j : Fin (B.k k)=>v (C j.succ)
  have cm i j : C i≠M j := by
    refine Fin.addCases (motive:=fun j=>C i≠M j) ?_ ?_ j
    · intro j
      refine Fin.addCases (motive:=fun j=>C i≠M (Fin.castAdd 2 j)) ?_ ?_ j
      · intro j;simpa only [M,entryJoin3_left] using B.dis k _ (Ne.symm ik) i j
      · intro j;simpa only [M,entryJoin3_middle] using B.dis k _ (Ne.symm jk) i j
    · intro j
      simp only [M,entryJoin3_right]
      exact Fin.addCases (m:=1) (n:=1) (motive:=fun j=>C i≠T j)
        (fun a=>by simpa only [T,Fin.addCases_left] using Ne.symm (B.da d k i))
        (fun a=>by simpa only [T,Fin.addCases_right] using Ne.symm (B.da e k i)) j
  have gc := simplex_family_compact_pair_geometry (fun l=>B.k l+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun l : Fin (B.k k)=>⟨k,l.succ⟩) id (fun t=>Nat.lt_succ_self t) p y yl P.iw P.iv
  have dk l : dot (p j).val (T0 l)=0 := by
    rw [dot_comm]
    simpa only [T0,C,Fin.addCases_left] using gc.2.1 l (Fin.castAdd f j)
  have tz a l : dot (H a) (T0 l)=0 := by
    refine Fin.cases (motive:=fun a=>dot (H a) (T0 l)=0) (dk l) ?_ a
    refine Fin.cases (motive:=fun a=>dot (H a.succ) (T0 l)=0) ((dot_comm _ _).trans (B.ed k l.succ d)) ?_
    refine Fin.cases (motive:=fun a=>dot (H a.succ.succ) (T0 l)=0) ((dot_comm _ _).trans (B.ed k l.succ e)) ?_
    intro a
    change dot (tails a) (T0 l)=0
    refine Fin.addCases (motive:=fun a=>dot (tails a) (T0 l)=0) ?_ ?_ a
    · intro a;simpa only [tails,joinVectors,Fin.addCases_left] using B.ao i k ik a.succ l.succ
    · intro a;simpa only [tails,joinVectors,Fin.addCases_right] using B.ao j k jk a.succ l.succ
  have span z zw zh (zc : ∀ (_ : Fin 1) j,dot (v (C j)) z=0) : z=(fun _=>0) :=
    any_orthogonal_three_family_full_span_six (by dsimp [a];omega) P.W0 H T0 geo.1 HI (B.tail_independent k) HW
      (fun u j=>wn _ (B.am k j.succ) u) tz z zw zh (fun j=>zc 0 j.succ)
  let pk := (p k).rebase τ ts
  have kl l : RealConverges (fun t=>orthogonalResidual (fun u=>P.W (τ t) (pk.p u)) (pk.h t)
      (coordinates (fun u=>Z (τ t) (C u)) (pk.α t)) l) 0 := by
    have K := recovery_limit_when_weight_positive _ _ _ _ kp pk.weightL (pk.valL l)
    have e : pk.val l/(P.cov k).pk.weight=0 := by
      change (p k).val l/(p k).weight=0
      rw [congrFun kv l]
      grind only
    rwa [e] at K
  obtain ⟨δ,ds,ed⟩ := simplex_family_with_zero_merge_target_edges_fiveSixResidual (fun _ : Fin 1=>B.k k)
    (fun t=>P.W (τ t)) P.W0 (fun a b=>LL _ _ (P.WL a b)) (fun t=>Z (τ t)) P.o good (fun t=>s (τ t))
    K P.H P.Q P.S P.G (fun t=>sp (τ t)) fr M Mm Mi α αp αm αrate H
    (fun _=>C) (fun _=>B.am k) (fun _=>cm) (fun a b ne=>(ne (Subsingleton.elim _ _)).elim)
    v ω (fun _=>B.az k) (fun _=>B.l k) (fun _=>B.lp k) (fun _=>B.lz k) span (fun _=>pk) (fun _=>kl)
    B.F B.fm Fd (fun u _=>B.fa u k) (fun a b=>by simpa only [yz] using LL _ _ (yl a b))
    αprobe (fun D h=>LL _ _ (P.iw D h)) (fun D h j=>LL _ _ (P.iv D h j))
  let ψ := fun t=>τ (δ t)
  have ps := strict_steps_compose_sequences τ δ ts ds
  exact stable_group_witness_from_head (fun _ : Fin 1=>B.k k) good Z B.F M (fun _=>C) Mm (fun _=>B.am k)
    (fun a _ b=>Ne.symm (cm b a)) (fun a b ne=>(ne (Subsingleton.elim _ _)).elim)
    (fun a u=>Ne.symm (Fd u a)) (fun _ a b=>Ne.symm (B.fa b k a))
    ψ ps (fun t=>α (δ t)) (fun t _=>(p k).α (ψ t))
    (fun t j=>le_of_lt (αp _ _)) (fun _=>αm _) (fun t _ j=>le_of_lt ((p k).ap _ _))
    (fun t _=>(p k).am _) ed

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
