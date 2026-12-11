import AWGNHistoricalCenteredGuardFamilyStageSeven
import AWGNFourteenthHistoryCoversFullSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_cover_two_guards_with_family_retained_full_span {m n f h a e b q : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (I : Fin q→Fin B.q) (Ii : Function.Injective I) (j : Fin B.q) (ji : ∀ a,j≠I a) (Gd : Fin 2→Fin B.b) (Gi : Function.Injective Gd)
    (pick : Fin b→Sigma (fun i : Fin q=>Fin (B.k (I i)+1)))
    (ti : CoordinateIndependent (fun a=>v (B.A (I (pick a).1) (pick a).2)))
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : (e+B.k j)+b=4)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ag : ∀ a,A a∈base) (ai : Function.Injective A)
    (jd : ∀ u l,B.A j u≠A l) (kd : ∀ i u l,B.A (I i) u≠A l) (da : ∀ d u,B.D (Gd d)≠A u)
    (fd : ∀ u l,B.F u≠A l)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (P.W0 a) (E b)=0)
    (ey : ∀ a b,dot (E a) (y b)=0)
    (jE : ∀ a u,dot (E a) (v (B.A j u))=0)
    (kE : ∀ i a u,dot (E a) (v (B.A (I i) u))=0)
    (gE : ∀ a d,dot (E a) (v (B.D (Gd d)))=0)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (xz : X.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (u : Fin 2→R) (rp : 0<r) (up : ∀ a,0<u a)
    (opp : X.val=(fun a=> -(r*(P.cov j).pk.val a+coordinates (fun d=>v (B.D (Gd d))) u a)))
    (ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun d : Fin 2=>v (B.D (Gd d)))))
    (jp : ∀ a,dot (E a) (P.cov j).pk.val=0)
    (kp : ∀ i a,dot (E a) (P.cov (I i)).pk.val=0)
    (jkP : ∀ i,dot (P.cov j).pk.val (P.cov (I i)).pk.val=0)
    (gkP : ∀ d i,dot (v (B.D (Gd d))) (P.cov (I i)).pk.val=0)
    (jy : ∀ u,dot (P.cov j).pk.val (y u)=0)
    (gy : ∀ d u,dot (v (B.D (Gd d))) (y u)=0) :
    Nonempty (DependentSizedSubtargetWitness (q+1) (fun D=>D∈base) Z B.F ((q+1)+f)) := by
  let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
  let U := fun a=>v (B.A (I (pick a).1) (pick a).2)
  let H := joinVectors E T
  let D : Fin 2→CentroidBlock m := fun d=>B.D (Gd d)
  let C := (P.cov j).pk.val
  let Y := Fin.cases (motive:=fun _=>Fin (n+7)→R) C H
  let V := fun a=>v (D a)
  let J := joinVectors Y V
  let G (z : Fin B.q) (a : Fin (B.k z+1)) :=
    simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun _ : Fin 1=>⟨z,a⟩) id (fun t=>Nat.lt_succ_self t) (fun u=>(P.cov u).pk) y yl P.iw P.iv
  have MC z a b : dot (v (B.A z a)) (P.cov b).pk.val=0 := by
    simpa only [Fin.addCases_left] using (G z a).2.1 0 (Fin.castAdd f b)
  have MY z a b : dot (v (B.A z a)) (y b)=0 := by
    simpa only [Fin.addCases_right] using (G z a).2.1 0 (Fin.natAdd B.q b)
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have w D (dg : D∈base) a : dot (P.W0 a) (v D)=0 := geo.2.1 _ dg _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) a
  have Hmix (z : Fin (n+7)→R) (ez : ∀ a,dot (E a) z=0) (tz : ∀ a,dot (T a) z=0) a : dot (H a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (H a) z=0)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_left] using ez a)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_right] using tz a) a
  have JC a : dot (H a) C=0 := Hmix _ jp (fun a=>MC j a.succ j) a
  have JG a d : dot (H a) (V d)=0 := Hmix _ (gE · d) (fun a=>B.ed j a.succ (Gd d)) a
  have HI := AwgnFieldProjection.independent_orthogonal_join E T ei (B.tail_independent j) (fun a b=>jE a b.succ)
  let R₀ : Fin 3→Fin (n+7)→R := Fin.cases C V
  have RV a b : dot (R₀ a) (H b)=0 :=
    Fin.cases (motive:=fun a=>dot (R₀ a) (H b)=0) ((dot_comm _ _).trans (JC b))
      (fun d=>(dot_comm _ _).trans (JG b d)) a
  let Bm := joinVectors R₀ H
  have bi : CoordinateIndependent Bm := AwgnFieldProjection.independent_orthogonal_join _ _ ind HI RV
  let prm : Fin ((e+B.k j+1)+2)→Fin (3+(e+B.k j)) :=
    Fin.addCases (motive:=fun _=>Fin (3+(e+B.k j))) (Fin.cases 0 (fun a=>Fin.natAdd 3 a))
      (fun a=>Fin.castAdd (e+B.k j) a.succ)
  have prmI : Function.Injective prm := by
    apply fin_join_injective_disjoint
    · intro a b e
      revert b
      refine Fin.cases (motive:=fun a=>∀ b,Fin.cases (motive:=fun _=>Fin (3+(e+B.k j))) 0
        (fun a=>Fin.natAdd 3 a) a=Fin.cases 0 (fun a=>Fin.natAdd 3 a) b→a=b) ?_ ?_ a
      · intro b
        exact Fin.cases (motive:=fun b=>(0:Fin (3+(e+B.k j)))=Fin.cases 0 (fun a=>Fin.natAdd 3 a) b→0=b)
          (fun _=>rfl) (fun b h=>False.elim (by have z:=congrArg Fin.val h;change 0=3+b.val at z;omega)) b
      · intro a b
        exact Fin.cases (motive:=fun b=>Fin.natAdd 3 a=Fin.cases 0 (fun a=>Fin.natAdd 3 a) b→a.succ=b)
          (fun h=>False.elim (by have z:=congrArg Fin.val h;change 3+a.val=0 at z;omega))
          (fun b h=>congrArg Fin.succ (Fin.ext (by have z:=congrArg Fin.val h;change 3+a.val=3+b.val at z;omega))) b
    · intro a b e
      apply Fin.ext
      have h:=congrArg Fin.val e
      change a.val+1=b.val+1 at h
      omega
    · intro a b
      refine Fin.cases (motive:=fun a=>Fin.cases (motive:=fun _=>Fin (3+(e+B.k j))) 0
        (fun a=>Fin.natAdd 3 a) a≠Fin.castAdd (e+B.k j) b.succ) ?_ ?_ a
      · intro h
        have z:=congrArg Fin.val h
        change 0=b.val+1 at z
        omega
      · intro a h
        have z:=congrArg Fin.val h
        change 3+a.val=b.val+1 at z
        have bl:=b.isLt
        omega
  have eqJ a : J a=Bm (prm a) :=
    Fin.addCases (motive:=fun a=>J a=Bm (prm a))
      (fun a=>Fin.cases (motive:=fun a=>J (Fin.castAdd 2 a)=Bm (prm (Fin.castAdd 2 a)))
        (by simp only [J,Y,prm,Bm,R₀,joinVectors,Fin.addCases_left,Fin.cases_zero];rfl)
        (fun a=>by simp only [J,Y,prm,Bm,joinVectors,Fin.addCases_left,Fin.cases_succ,Fin.addCases_right]) a)
      (fun a=>by simp only [J,prm,Bm,R₀,V,joinVectors,Fin.addCases_right,Fin.addCases_left,Fin.cases_succ]) a
  have Jind : CoordinateIndependent J := by
    rw [funext eqJ]
    exact independent_injective_owner_subframe Bm bi prm prmI
  have Jmix (z : Fin (n+7)→R) (cp : dot C z=0) (gp : ∀ d,dot (V d) z=0)
      (hp : ∀ a,dot (H a) z=0) a : dot (J a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (J a) z=0)
      (fun a=>Fin.cases (motive:=fun a=>dot (J (Fin.castAdd 2 a)) z=0)
        (by simpa only [J,Y,joinVectors,Fin.addCases_left,Fin.cases_zero] using cp)
        (fun a=>by simpa only [J,Y,joinVectors,Fin.addCases_left,Fin.cases_succ] using hp a) a)
      (fun d=>by simpa only [J,joinVectors,Fin.addCases_right] using gp d) a
  have jw a b : dot (P.W0 a) (J b)=0 := (dot_comm _ _).trans (Jmix _
    ((dot_comm _ _).trans ((P.cov j).pk.Wval a)) (fun d=>(dot_comm _ _).trans (w _ (B.dm (Gd d)) a))
    (Hmix _ (fun b=>(dot_comm _ _).trans (ew a b)) (fun b=>(dot_comm _ _).trans (w _ (B.am j b.succ) a))) b)
  have jy' a b : dot (J a) (y b)=0 := Jmix _ (jy b) (gy · b)
    (Hmix _ (ey · b) (fun a=>MY j a.succ b)) a
  obtain ⟨rate⟩ := (P.cov j).centered P.WL P.frame (B.am j) jz (B.lp j) (B.lm j) (B.lz j) (fun a b=>P.iv _ (B.am j a) b)
  have xn : ∃ i,X.val i≠0 := by
    apply Classical.byContradiction
    intro no
    have z : X.val=(fun _=>0) := funext (fun a=>Classical.byContradiction (fun h=>no ⟨a,h⟩))
    have mz := X.mass
    rw [xz,z] at mz
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mz
    grind only
  obtain ⟨L'⟩ := historical_centered_head_guard_family_calibrated_stage_seven L σ ss X (P.cov j).pk rate
    Fin.succ (fun _=>rfl) ag (B.am j) ai (B.ai j) (fun a b=>Ne.symm (jd b a))
    D (fun d=>B.dm (Gd d)) (fun d=>B.dz (Gd d)) da (fun d=>B.da (Gd d) j)
    (fun _ _ e=>Gi (B.di e)) 0 0 K0 sp P.WL P.iw P.iv
    r u rp up xz jz opp xn Jind jw
  let M := entryJoin3 A (B.A j) D
  have sep Z' (aa : ∀ a,Z'≠A a) (ja : ∀ a,Z'≠B.A j a) (da' : ∀ d,Z'≠D d) b : Z'≠M b := by
    refine Fin.addCases (motive:=fun b=>Z'≠M b) ?_ ?_ b
    · intro b
      refine Fin.addCases (motive:=fun b=>Z'≠M (Fin.castAdd 2 b)) ?_ ?_ b
      · intro b;simpa only [M,entryJoin3_left] using aa b
      · intro b;simpa only [M,entryJoin3_middle] using ja b
    · intro b;simpa only [M,entryJoin3_right] using da' b
  have mg b : M b∈base := by
    refine Fin.addCases (motive:=fun b=>M b∈base) ?_ ?_ b
    · intro b
      refine Fin.addCases (motive:=fun b=>M (Fin.castAdd 2 b)∈base) ?_ ?_ b
      · intro b;simpa only [M,entryJoin3_left] using ag b
      · intro b;simpa only [M,entryJoin3_middle] using B.am j b
    · intro b;simpa only [M,D,entryJoin3_right] using B.dm (Gd b)
  have mi : Function.Injective M := fin_join_injective_disjoint _ _
    (fin_join_injective_disjoint _ _ ai (B.ai j) (fun a b=>Ne.symm (jd b a)))
    (fun _ _ e=>Gi (B.di e)) (fun a d=>Fin.addCases
      (motive:=fun a=>Fin.addCases A (B.A j) a≠D d)
      (fun a=>by simpa only [Fin.addCases_left] using Ne.symm (da d a))
      (fun a=>by simpa only [Fin.addCases_right] using Ne.symm (B.da (Gd d) j a)) a)
  let Q := joinVectors J U
  have qu a b : dot (J a) (U b)=0 := Jmix _
    ((dot_comm _ _).trans (MC _ (pick b).2 j)) (fun d=>(dot_comm _ _).trans (B.ed _ (pick b).2 (Gd d)))
    (Hmix _ (fun a=>kE (pick b).1 a (pick b).2) (fun a=>B.ao j _ (ji _) a.succ (pick b).2)) a
  have qi := AwgnFieldProjection.independent_orthogonal_join J U Jind ti qu
  have qw a b : dot (P.W0 a) (Q b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using jw a b)
    (fun b=>by simpa only [Q,U,joinVectors,Fin.addCases_right] using w _ (B.am _ (pick b).2) a) b
  have qy a b : dot (Q a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (Q a) (y b)=0)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using jy' a b)
    (fun a=>by simpa only [Q,U,joinVectors,Fin.addCases_right] using MY _ (pick a).2 b) a
  have qp i a : dot (Q a) (P.cov (I i)).pk.val=0 := Fin.addCases (motive:=fun a=>dot (Q a) (P.cov (I i)).pk.val=0)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using
      (Jmix _ (jkP i) (fun d=>gkP d i) (Hmix _ (kp i) (fun a=>MC j a.succ (I i))) a))
    (fun a=>by simpa only [Q,U,joinVectors,Fin.addCases_right] using MC _ (pick a).2 (I i)) a
  exact B.history_covers_full_span I Ii pick P sp y yl (by omega) L' mg mi
    (fun i u=>sep _ (kd i u) (B.dis (I i) j (Ne.symm (ji i)) u) (fun d=>Ne.symm (B.da (Gd d) _ u)))
    (fun a=>sep _ (fd a) (B.fa a j) (fun d=>Ne.symm (B.df (Gd d) a))) qi qw qy qp

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
