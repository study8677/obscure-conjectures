import AWGNIndependentTwoBeforeTails
import AWGNTenthLowVariableSimplexLabelsSixResidual
import AWGNCodimTwoThreeDivergenceRoutes
import AWGNDualSimplexSingletonPhysicalTargetSixResidual
import AWGNAnyOrthogonalThreeFamilyFullSpanSix
import AWGNStableGroupWitnessFromHead

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 26000000 in
theorem TenthLowFamilyLabelsSixResidual.rank_four_guard_triple_terminal {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+6)→R}
    (B : TenthLowFamilyLabelsSixResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+6)→R} {s : Nat→R} {K : R}
    (P : TenthVariableSimplexFrameSixResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j k : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k) (rank : (B.k i+B.k j)+B.k k=4)
    (d : Fin B.b) (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (kp : 0<(P.cov k).pk.weight) (kv : (P.cov k).pk.val=(fun _=>0))
    (tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d)))
    (ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d))))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+6)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) (yz : ∀ i,y i=(fun _=>0)) :
    Nonempty (StableGroupTargetWitness 2 (fun D=>D∈base) Z B.F) := by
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
  let C := B.A k
  have cancel x : (p i).val x+r*q x+u*v D x=0 := by
    have G := awgn_normalize_quad a b c 0 ((p i).val x) (q x) (v D x) 0 ap
      (by simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using rel x)
    simpa only [r,u,AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.add_zero] using G
  let T := joinVectors (fun x : Fin (B.k i)=>v (A x.succ)) (fun x : Fin (B.k j)=>v (B1 x.succ))
  let E : Fin (((B.k i+B.k j)+1)+1)→Fin (n+6)→R := Fin.cases q (Fin.cases (v D) T)
  let T₀ := fun a : Fin (B.k k)=>v (C a.succ)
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
  have ET a b : dot (E a) (T₀ b)=0 := Fin.cases (motive:=fun a=>dot (E a) (T₀ b)=0) (qA k b)
    (Fin.cases (motive:=fun a=>dot (E a.succ) (T₀ b)=0) ((dot_comm _ _).trans (B.ed k b.succ d))
      (fun t=>Fin.addCases (motive:=fun t=>dot (T t) (T₀ b)=0)
        (fun l=>by simpa only [T,joinVectors,Fin.addCases_left] using B.ao i k ik l.succ b.succ)
        (fun l=>by simpa only [T,joinVectors,Fin.addCases_right] using B.ao j k jk l.succ b.succ) t)) a
  have span x xw xe (xc : ∀ (a : Fin 1) j,dot (v (C j)) x=0) : x=(fun _=>0) :=
    any_orthogonal_three_family_full_span_six (by omega) P.W0 E T₀ geo.1 EI (B.tail_independent k) EW
      (fun a b=>norm (C b.succ) (B.am k b.succ) a) ET x xw xe (fun b=>xc 0 b.succ)
  obtain ⟨Ri⟩ := (P.cov i).centered P.WL P.frame (B.am i) iz (B.lp i) (B.lm i) (B.lz i) (fun a=>P.iv _ (B.am i a))
  obtain ⟨Rj⟩ := (P.cov j).centered P.WL P.frame (B.am j) jz (B.lp j) (B.lm j) (B.lz j) (fun a=>P.iv _ (B.am j a))
  obtain ⟨σ,ss,γ,gp,gm,edges⟩ := dual_simplex_singleton_positive_span_targets_fiveSixResidual (fun _ : Fin 1=>B.k k)
    P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G K0 sp P.frame A B1 D (fun _=>C)
    (B.am i) (B.am j) (B.dm d) (fun _=>B.am k) (B.ai i) (B.ai j) (B.dis j i (Ne.symm ij)) (B.da d i) (B.da d j)
    (fun _=>B.dis k i (Ne.symm ik)) (fun _=>B.dis k j (Ne.symm jk)) (fun _ a=>Ne.symm (B.da d k a))
    (fun a b ne=>(ne (Subsingleton.elim _ _)).elim)
    v ω (B.dz d) (p i) (p j) (fun _=>p k) Ri Rj iz jz (fun _=>B.az k) (fun _=>kp) (fun _ a=>congrFun kv a)
    (fun _=>B.l k) (fun _=>B.lp k) (fun _=>B.lz k)
    B.F B.fm (fun a=>B.fa a i) (fun a=>B.fa a j) (fun a=>Ne.symm (B.df d a)) (fun a _=>B.fa a k)
    (fun a b=>by simpa only [yz] using yl a b) r u rp up cancel EI span P.iw P.iv
  let M : Fin (((B.k i+1)+(B.k j+1))+1)→CentroidBlock m := entryJoin3 A B1 (fun _ : Fin 1=>D)
  have me (motive : CentroidBlock m→Prop)
      (ai : ∀ a,motive (A a)) (bj : ∀ a,motive (B1 a)) (gd : motive D) a : motive (M a) := by
    refine Fin.addCases (motive:=fun a=>motive (M a)) ?_ ?_ a
    · intro a
      refine Fin.addCases (motive:=fun a=>motive (M (Fin.castAdd 1 a))) ?_ ?_ a
      · intro a;simpa only [M,entryJoin3_left] using ai a
      · intro a;simpa only [M,entryJoin3_middle] using bj a
    · intro a;simpa only [M,entryJoin3_right] using gd
  have mg a : good (M a) := me good (B.am i) (B.am j) (B.dm d) a
  have md a j : M a≠C j := me (fun x=>x≠C j) (fun a=>B.dis i k ik a j) (fun a=>B.dis _ _ jk a j) (B.da d k j) a
  have mf a u : M a≠B.F u := me (fun x=>x≠B.F u) (fun a=>Ne.symm (B.fa u i a))
    (fun a=>Ne.symm (B.fa u j a)) (B.df d u) a
  exact stable_group_witness_from_head (fun _ : Fin 1=>B.k k) good Z B.F M (fun _=>C) mg (fun _=>B.am k)
    (fun a _=>md a) (fun a b ne=>(ne (Subsingleton.elim _ _)).elim) mf (fun _ a b=>Ne.symm (B.fa b k a))
    σ ss γ (fun t _=>(p k).α (σ t)) (fun t j=>le_of_lt (gp t j)) gm
    (fun t _ j=>le_of_lt ((p k).ap _ _)) (fun t _=>(p k).am _) edges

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
