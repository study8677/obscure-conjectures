import AWGNFourteenthBothGuardsOpposedOnly
import AWGNHistoryRetainedOpposedCalibratedStageSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_one_cover_opposed_arbitrary_retained_full_span {m n f h a e b q : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (j : Fin B.q)
    (I : Fin q→Fin B.q) (Ii : Function.Injective I) (ij : ∀ i,I i≠j)
    (pick : Fin b→Sigma (fun i : Fin q=>Fin (B.k (I i)+1)))
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : (e+B.k j)+b=6)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ag : ∀ a,A a∈base) (ai : Function.Injective A)
    (jd : ∀ u l,B.A j u≠A l) (kd : ∀ i u l,B.A (I i) u≠A l)
    (fd : ∀ u l,B.F u≠A l)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (P.W0 a) (E b)=0)
    (ey : ∀ a b,dot (E a) (y b)=0)
    (jE : ∀ a u,dot (E a) (v (B.A j u))=0)
    (kE : ∀ i a u,dot (E a) (v (B.A (I i) u))=0)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L P.W0 ω v σ)
    (xz : X.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (opp : ∀ u,X.val u+r*(P.cov j).pk.val u=0)
    (jkP : ∀ i,dot (P.cov j).pk.val (P.cov (I i)).pk.val=0)
    (jy : ∀ u,dot (P.cov j).pk.val (y u)=0) :
    (∀ a,dot (E a) (P.cov j).pk.val=0) →
    (∀ i a,dot (E a) (P.cov (I i)).pk.val=0) →
    CoordinateIndependent (fun a=>v (B.A (I (pick a).1) (pick a).2)) →
    Nonempty (DependentSizedSubtargetWitness (q+1) (fun D=>D∈base) Z B.F ((q+1)+f)) := by
  intro Ej Ek Ui
  let T := fun a : Fin (B.k j)=>v (B.A j a.succ)
  let U := fun a=>v (B.A (I (pick a).1) (pick a).2)
  let H := joinVectors E T
  have HI : CoordinateIndependent H := AwgnFieldProjection.independent_orthogonal_join _ _
    ei (B.tail_independent j) (fun a b=>jE a b.succ)
  let sel : Fin (B.k j+b)→Sigma (fun a : Fin B.q=>Fin (B.k a+1)) :=
    Fin.addCases (fun u : Fin (B.k j)=>⟨j,u.succ⟩)
      (fun u : Fin b=>⟨I (pick u).1,(pick u).2⟩)
  have Jsel u : sel (Fin.castAdd b u)=⟨j,u.succ⟩ := Fin.addCases_left u
  have Ksel u : sel (Fin.natAdd (B.k j) u)=⟨I (pick u).1,(pick u).2⟩ := Fin.addCases_right u
  have JA u : B.A (sel (Fin.castAdd b u)).1 (sel (Fin.castAdd b u)).2=B.A j u.succ := by rw [Jsel]
  have KA u : B.A (sel (Fin.natAdd (B.k j) u)).1 (sel (Fin.natAdd (B.k j) u)).2=
      B.A (I (pick u).1) (pick u).2 := by rw [Ksel]
  have G := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    sel id (fun t=>Nat.lt_succ_self t) (fun l=>(P.cov l).pk) y yl P.iw P.iv
  have JT a z : dot (T a) (P.cov z).pk.val=0 := by
    simpa only [Fin.addCases_left,JA,T] using G.2.1 (Fin.castAdd b a) (Fin.castAdd f z)
  have KT a b : dot (U a) (P.cov b).pk.val=0 := by
    simpa only [Fin.addCases_left,KA,U] using G.2.1 (Fin.natAdd (B.k j) a) (Fin.castAdd f b)
  have JY a z : dot (T a) (y z)=0 := by
    simpa only [Fin.addCases_right,JA,T] using G.2.1 (Fin.castAdd b a) (Fin.natAdd B.q z)
  have KY a b : dot (U a) (y b)=0 := by
    simpa only [Fin.addCases_right,KA,U] using G.2.1 (Fin.natAdd (B.k j) a) (Fin.natAdd B.q b)
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have w D (dg : D∈base) a : dot (P.W0 a) (v D)=0 := geo.2.1 _ dg _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) a
  have HW a b : dot (P.W0 a) (H b)=0 :=
    Fin.addCases (motive:=fun b=>dot (P.W0 a) (H b)=0)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_left] using ew a b)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_right,T] using w _ (B.am j b.succ) a) b
  have HJ b : dot (H b) (P.cov j).pk.val=0 :=
    Fin.addCases (motive:=fun b=>dot (H b) (P.cov j).pk.val=0)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_left] using Ej b)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_right] using JT b j) b
  have HK i b : dot (H b) (P.cov (I i)).pk.val=0 :=
    Fin.addCases (motive:=fun b=>dot (H b) (P.cov (I i)).pk.val=0)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_left] using Ek i b)
      (fun b=>by simpa only [H,joinVectors,Fin.addCases_right] using JT b (I i)) b
  have HY a b : dot (H a) (y b)=0 :=
    Fin.addCases (motive:=fun a=>dot (H a) (y b)=0)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_left] using ey a b)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_right] using JY a b) a
  have HT a b : dot (H a) (U b)=0 :=
    Fin.addCases (motive:=fun a=>dot (H a) (U b)=0)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_left,U] using kE (pick b).1 a (pick b).2)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_right,T,U] using B.ao j (I (pick b).1) (Ne.symm (ij _)) a.succ (pick b).2) a
  obtain ⟨rates⟩ := (P.cov j).centered P.WL P.frame (B.am j) jz (B.lp j) (B.lm j) (B.lz j)
    (fun u t=>P.iv _ (B.am j u) t)
  have cancel : X.val=(fun u=> -(r*(P.cov j).pk.val u)) := by
    funext u
    have eq:=opp u
    grind only
  obtain ⟨ji,jw,jy,ext,mg,mi,sep,⟨L'⟩⟩ :=
    history_retained_opposed_calibrated_stage_seven L σ ss X (P.cov j).pk rates Fin.succ
      (fun _=>rfl) ag (B.am j) ai (B.ai j) (fun u d=>Ne.symm (jd d u)) 0 0 K0 sp P.WL P.iw P.iv
      r rp xz jz cancel HI HW HJ y jy HY
  let Q := joinVectors (joinVectors (Fin.cases (P.cov j).pk.val H) (fun a : Fin 0=>v (Fin.elim0 a))) U
  have qi : CoordinateIndependent Q := AwgnFieldProjection.independent_orthogonal_join _ _ ji Ui
    (fun a b=>ext (U b) ((dot_comm _ _).trans (KT b j)) (fun a=>HT a b) a)
  have qw a b : dot (P.W0 a) (Q b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using jw a b)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right,U] using w _ (B.am _ (pick b).2) a) b
  have qy a b : dot (Q a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (Q a) (y b)=0)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using jy a b)
    (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using KY a b) a
  have qc i a : dot (Q a) (P.cov (I i)).pk.val=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) (P.cov (I i)).pk.val=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using ext _ (jkP i) (HK i) a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using KT a (I i)) a
  exact B.history_covers_full_span I Ii pick P sp y yl (by omega) L' mg mi
    (fun i u=>sep _ (kd i u) (B.dis (I i) j (ij i) u))
    (fun u=>sep _ (fd u) (B.fa u j)) qi qw qy qc

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
