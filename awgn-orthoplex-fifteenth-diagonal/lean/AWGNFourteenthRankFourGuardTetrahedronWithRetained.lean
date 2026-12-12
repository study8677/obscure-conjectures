import AWGNPreparedMergeRetainedCoverFullSpan
import AWGNFourCoefficientSupport
import AWGNThreeSimplexOneGuardPhysicalReady
import AWGNIndependentThreeBeforeTails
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
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_guard_tetrahedron_with_retained {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (I : Fin 3→Fin B.q) (Ii : Function.Injective I) (Iz : ∀ i,(P.cov (I i)).pk.weight=0)
    (g : Fin B.b) (c : Fin 4→R) (cp : ∀ i,0<c i)
    (cz : coordinates (Fin.cases (motive:=fun _=>Fin (n+7)→R) (P.cov (I 0)).pk.val
      (Fin.cases (P.cov (I 1)).pk.val (Fin.cases (P.cov (I 2)).pk.val (fun _ : Fin 1=>v (B.D g))))) c=(fun _=>0))
    (CInd : CoordinateIndependent (Fin.cases (P.cov (I 1)).pk.val
      (Fin.cases (P.cov (I 2)).pk.val (fun _ : Fin 1=>v (B.D g)))))
    (l : Fin B.q) (li : ∀ a,l≠I a)
    (orth : ∀ a,dot
      (Fin.cases (motive:=fun _=>Fin (n+7)→R) (P.cov (I 0)).pk.val
        (Fin.cases (P.cov (I 1)).pk.val (Fin.cases (P.cov (I 2)).pk.val (fun _ : Fin 1=>v (B.D g)))) a)
      (P.cov l).pk.val=0)
    (rank : ((B.k (I 0)+B.k (I 1))+B.k (I 2))+B.k l=4)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yL : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) := by
  classical
  let i := I 0
  let j := I 1
  let k := I 2
  have ij : i≠j := fun e=>(by decide : (0:Fin 3)≠1) (Ii e)
  have ik : i≠k := fun e=>(by decide : (0:Fin 3)≠2) (Ii e)
  have jk : j≠k := fun e=>(by decide : (1:Fin 3)≠2) (Ii e)
  let p := fun i=>(P.cov i).pk
  let good := fun D=>D∈base
  let A := B.A i
  let C := B.A j
  let D := B.A k
  let e := (B.k i+B.k j)+B.k k
  let tails : Fin e→Fin (n+7)→R := entryJoin3 (fun u : Fin (B.k i)=>v (A u.succ))
    (fun u : Fin (B.k j)=>v (C u.succ)) (fun u : Fin (B.k k)=>v (D u.succ))
  let pick : Fin e→Sigma (fun u : Fin B.q=>Fin (B.k u+1)) :=
    entryJoin3 (fun u : Fin (B.k i)=>⟨i,u.succ⟩) (fun u : Fin (B.k j)=>⟨j,u.succ⟩) (fun u : Fin (B.k k)=>⟨k,u.succ⟩)
  let E : Fin (e+1+1+1)→Fin (n+7)→R := Fin.cases (p j).val (Fin.cases (p k).val (Fin.cases (v (B.D g)) tails))
  have geom := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz pick id
    (fun t=>Nat.lt_succ_self t) p y yL P.iw P.iv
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
  let h := c 3/c 0
  have rp := (dual_positive_quantities_nonzero _ _ (cp 1) (cp 0)).2.2.2
  have qp := (dual_positive_quantities_nonzero _ _ (cp 2) (cp 0)).2.2.2
  have hp := (dual_positive_quantities_nonzero _ _ (cp 3) (cp 0)).2.2.2
  have rel a : (p i).val a+r*(p j).val a+q*(p k).val a+h*v (B.D g) a=0 := by
    have Z := congrFun cz a
    rw [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at Z
    change c 0*(p i).val a+(c 1*(p j).val a+(c 2*(p k).val a+c 3*v (B.D g) a))=0 at Z
    exact awgn_normalize_quad (c 0) (c 1) (c 2) (c 3) ((p i).val a) ((p j).val a)
      ((p k).val a) (v (B.D g) a) (cp 0) (by grind only)
  have nG u : dot (P.W0 u) (v (B.D g))=0 := geo.2.1 _ (B.dm g) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm g)) u
  have tG u : dot (tails u) (v (B.D g))=0 := by rw [matchTail];exact B.ed _ _ _
  have EI : CoordinateIndependent E := independent_three_then_tail (p j).val (p k).val (v (B.D g)) tails
    CInd tInd (fun u=>(dot_comm _ _).trans (tMacro u j)) (fun u=>(dot_comm _ _).trans (tMacro u k))
    (fun u=>(dot_comm _ _).trans (tG u))
  have En a b : dot (P.W0 a) (E b)=0 :=
    Fin.cases (motive:=fun b=>dot (P.W0 a) (E b)=0) ((p j).Wval a)
      (Fin.cases (motive:=fun b=>dot (P.W0 a) (E b.succ)=0) ((p k).Wval a)
        (Fin.cases (motive:=fun b=>dot (P.W0 a) (E b.succ.succ)=0) (nG a) (wt a))) b
  let R4 : Fin 4→Fin (n+7)→R := Fin.cases (p i).val
    (Fin.cases (p j).val (Fin.cases (p k).val (fun _ : Fin 1=>v (B.D g))))
  have below r (rz : (p r).weight=0) u : dot (p r).val (y u)≤0 :=
    normalized_relative_pair_score_nonpositive _
      (fun t=>orthogonalResidual (fun j=>P.W t ((p r).p j)) ((p r).h t)
        (coordinates (fun j=>Z t (B.A r j)) ((p r).α t)))
      (fun t=>Z t (B.F u))
      (fun t=>compactSiteWeight (fun _ : Fin 1=>orthogonalResidual (fun j=>P.W t ((p r).p j)) ((p r).h t)
        (coordinates (fun j=>Z t (B.A r j)) ((p r).α t))) 0)
      (fun _=>1) K 0 1 (p r).val (y u)
      (covering_simplex_external_relative (p r) _ (B.fm u) (B.fa u r))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>by grind only)
      (rz ▸ (p r).weightL) (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul])
      (p r).valL (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using yL u j)
  have gy u : dot (v (B.D g)) (y u)≤0 :=
    projected_polar_from_diverging_anchor (fun t=>Z t (B.D g)) (fun t=>Z t (B.F u))
      (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (B.D g)) 0) _ _ K
      (fun _=>le_of_lt (compact_weight_positive _ _)) (B.dz g ▸ P.iw _ (B.dm g))
      (P.iv _ (B.dm g)) (yL u)
      (fun t=>P.frame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 t _ _ (B.dm g) (B.fm u) (B.df g u))
  have below4 u a : dot (R4 a) (y u)≤0 :=
    Fin.cases (motive:=fun a=>dot (R4 a) (y u)≤0) (below i (Iz 0) u)
      (Fin.cases (motive:=fun a=>dot (R4 a.succ) (y u)≤0) (below j (Iz 1) u)
        (Fin.cases (motive:=fun a=>dot (R4 a.succ.succ) (y u)≤0) (below k (Iz 2) u) (fun _=>gy u))) a
  have yz u a : dot (R4 a) (y u)=0 :=
    positive_dependency_polar_is_orthogonal R4 c cp cz (y u) (below4 u) a
  have Ey a b : dot (E a) (y b)=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (y b)=0) (yz b 1)
      (Fin.cases (motive:=fun a=>dot (E a.succ) (y b)=0) (yz b 2)
        (Fin.cases (motive:=fun a=>dot (E a.succ.succ) (y b)=0) (yz b 3)
          (fun a=>by
            change dot (tails a) (y b)=0
            rw [matchTail]
            simpa only [Fin.addCases_right] using geom.2.1 a (Fin.natAdd B.q b)))) a
  obtain ⟨RA⟩ := (P.cov i).centered P.WL P.frame (B.am i) (Iz 0) (B.lp i) (B.lm i) (B.lz i) (fun l=>P.iv _ (B.am i l))
  obtain ⟨RB⟩ := (P.cov j).centered P.WL P.frame (B.am j) (Iz 1) (B.lp j) (B.lm j) (B.lz j) (fun l=>P.iv _ (B.am j l))
  obtain ⟨RC⟩ := (P.cov k).centered P.WL P.frame (B.am k) (Iz 2) (B.lp k) (B.lm k) (B.lz k) (fun l=>P.iv _ (B.am k l))
  obtain ⟨J,α,αp,αm,αrate,αprobe⟩ := three_simplex_one_guard_physical_ready
    P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G K0 P.frame A C D (B.am i) (B.am j) (B.am k)
    (B.ai i) (B.ai j) (B.ai k) (B.dis j i (Ne.symm ij)) (B.dis k i (Ne.symm ik)) (B.dis k j (Ne.symm jk))
    (B.D g) (B.dm g) (B.da g i) (B.da g j) (B.da g k)
    v (p i) (p j) (p k) RA RB RC (Iz 0) (Iz 1) (Iz 2) r q h rp qp hp
    (B.dz g ▸ P.iw _ (B.dm g)) (P.iv _ (B.dm g)) rel EI
  let Cores := entryJoin3 A C D
  have Xi : Function.Injective Cores := fin_join_injective_disjoint _ _ (fin_join_injective_disjoint _ _ (B.ai i) (B.ai j)
    (B.dis i j ij)) (B.ai k) (fun a b=>Fin.addCases (motive:=fun a=>Fin.addCases A C a≠D b)
      (fun a=>by simpa only [Fin.addCases_left] using B.dis i k ik a b)
      (fun a=>by simpa only [Fin.addCases_right] using B.dis j k jk a b) a)
  have Xmem u : Cores u∈base := by
    refine Fin.addCases (motive:=fun u=>Cores u∈base) ?_ ?_ u
    · intro u
      refine Fin.addCases (motive:=fun u=>Cores (Fin.castAdd (B.k k+1) u)∈base) ?_ ?_ u
      · intro u;simpa only [Cores,entryJoin3_left] using B.am i u
      · intro u;simpa only [Cores,entryJoin3_middle] using B.am j u
    · intro u;simpa only [Cores,entryJoin3_right] using B.am k u
  have Xsep X (xi : ∀ a,X≠A a) (xj : ∀ a,X≠C a) (xk : ∀ a,X≠D a) u : X≠Cores u := by
    refine Fin.addCases (motive:=fun u=>X≠Cores u) ?_ ?_ u
    · intro u
      refine Fin.addCases (motive:=fun u=>X≠Cores (Fin.castAdd (B.k k+1) u)) ?_ ?_ u
      · intro u;simpa only [Cores,entryJoin3_left] using xi u
      · intro u;simpa only [Cores,entryJoin3_middle] using xj u
    · intro u;simpa only [Cores,entryJoin3_right] using xk u
  let M := appendReservedOwner Cores (B.D g)
  have Mi : Function.Injective M := append_reserved_owner_injective _ _ Xi
    (fun u=>Ne.symm (Xsep _ (B.da g i) (B.da g j) (B.da g k) u))
  have Mm u : M u∈base := Fin.addCases (motive:=fun u=>M u∈base)
    (fun u=>by simpa only [M,append_reserved_owner_left] using Xmem u)
    (fun _=>by simpa only [M,append_reserved_owner_right] using B.dm g) u
  have Fd l u : B.F l≠M u := Fin.addCases (motive:=fun u=>B.F l≠M u)
    (fun u=>by simpa only [M,append_reserved_owner_left] using Xsep _ (B.fa l i) (B.fa l j) (B.fa l k) u)
    (fun _=>by simpa only [M,append_reserved_owner_right] using Ne.symm (B.df g l)) u
  let τ := fun t=>t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let L := fun (u : Nat→R) (a : R) (H : RealConverges u a)=>limit_along_strict_steps u a H τ ts
  let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G τ ts P.frame
  let T := fun a : Fin (B.k l)=>v (B.A l a.succ)
  have Ld a b : B.A l a≠M b := Fin.addCases (motive:=fun b=>B.A l a≠M b)
    (fun b=>by simpa only [M,append_reserved_owner_left] using
      (Xsep _ (B.dis l i (li 0) a) (B.dis l j (li 1) a) (B.dis l k (li 2) a) b))
    (fun _=>by simpa only [M,append_reserved_owner_right] using Ne.symm (B.da g l a)) b
  have geoL := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o good
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a : Fin (B.k l)=>⟨l,a.succ⟩) id (fun t=>Nat.lt_succ_self t) p y yL P.iw P.iv
  have TM a b : dot (T a) (p b).val=0 := by
    simpa only [T,Fin.addCases_left] using geoL.2.1 a (Fin.castAdd f b)
  have TY a b : dot (T a) (y b)=0 := by
    simpa only [T,Fin.addCases_right] using geoL.2.1 a (Fin.natAdd B.q b)
  have TW a b : dot (P.W0 a) (T b)=0 := geo.2.1 _ (B.am l b.succ) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.am l b.succ)) a
  have tailOrth a b : dot (tails a) (T b)=0 := by
    refine Fin.addCases (motive:=fun a=>dot (tails a) (T b)=0) ?_ ?_ a
    · intro a
      refine Fin.addCases (motive:=fun a=>dot (tails (Fin.castAdd (B.k k) a)) (T b)=0) ?_ ?_ a
      · intro a;simpa only [tails,entryJoin3_left,T] using B.ao i l (Ne.symm (li 0)) a.succ b.succ
      · intro a;simpa only [tails,entryJoin3_middle,T] using B.ao j l (Ne.symm (li 1)) a.succ b.succ
    · intro a;simpa only [tails,entryJoin3_right,T] using B.ao k l (Ne.symm (li 2)) a.succ b.succ
  have ET a b : dot (E a) (T b)=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (T b)=0) ((dot_comm _ _).trans (TM b j))
      (Fin.cases (motive:=fun a=>dot (E a.succ) (T b)=0) ((dot_comm _ _).trans (TM b k))
        (Fin.cases (motive:=fun a=>dot (E a.succ.succ) (T b)=0)
          ((dot_comm _ _).trans (B.ed l b.succ g)) (fun a=>tailOrth a b))) a
  have EP a : dot (E a) (p l).val=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (p l).val=0) (orth 1)
      (Fin.cases (motive:=fun a=>dot (E a.succ) (p l).val=0) (orth 2)
        (Fin.cases (motive:=fun a=>dot (E a.succ.succ) (p l).val=0) (orth 3)
          (fun a=>tMacro a l))) a
  obtain ⟨out⟩ := prepared_single_merge_retained_cover_full_span fr ω v B.F y M Mm Mi
    (B.A l) (B.am l) Ld (B.az l) (B.l l) (B.lp l) (B.lz l) ((p l).rebase τ ts)
    B.fm B.fi Fd (fun a b=>B.fa a l b) (fun i j=>L _ _ (yL i j)) E EI En Ey
    (by change e+B.k l=4 at rank; omega) ET EP (B.tail_independent l) TW TY (TM · l)
    (fun i j=>L _ _ (P.WL i j)) (fun t=>sp (τ t))
    (fun D h=>L _ _ (P.iw D h)) (fun D h j=>L _ _ (P.iv D h j)) α αp αm αrate αprobe
  exact ⟨out.unbase ts⟩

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
