import AWGNHistoryRetainedOpposedCalibratedStageExactSeven
import AWGNFourteenthHistoryCoversFullSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_absorbs_cover_family_retained_full_span {m n f h a e b q : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (I : Fin q→Fin B.q) (Ii : Function.Injective I) (j : Fin B.q) (ji : ∀ a,j≠I a)
    (pick : Fin b→Sigma (fun i : Fin q=>Fin (B.k (I i)+1)))
    (ti : CoordinateIndependent (fun a=>v (B.A (I (pick a).1) (pick a).2)))
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : (e+B.k j)+b=6)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ag : ∀ a,A a∈base) (ai : Function.Injective A)
    (jd : ∀ u a,B.A j u≠A a) (kd : ∀ i u a,B.A (I i) u≠A a) (fd : ∀ u a,B.F u≠A a)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (P.W0 a) (E b)=0)
    (ey : ∀ a b,dot (E a) (y b)=0)
    (jE : ∀ a b,dot (E a) (v (B.A j b))=0)
    (kE : ∀ i a b,dot (E a) (v (B.A (I i) b))=0)
    (ej : ∀ a,dot (E a) (P.cov j).pk.val=0)
    (ek : ∀ i a,dot (E a) (P.cov (I i)).pk.val=0)
    (jp : ∀ i,dot (P.cov j).pk.val (P.cov (I i)).pk.val=0)
    (jy : ∀ i,dot (P.cov j).pk.val (y i)=0)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (xz : X.weight=0) (jz : (P.cov j).pk.weight=0) (r : R) (rp : 0<r)
    (opp : ∀ a,X.val a+r*(P.cov j).pk.val a=0) :
    Nonempty (DependentSizedSubtargetWitness (q+1) (fun D=>D∈base) Z B.F ((q+1)+f)) := by
  let U := fun a : Fin (B.k j)=>v (B.A j a.succ)
  let H := joinVectors E U
  let geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have dw D (dg : D∈base) a : dot (P.W0 a) (v D)=0 := geo.2.1 _ dg _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ dg) a
  let g (z : Fin B.q) (b : Fin (B.k z+1)) :=
    simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun _ : Fin 1=>⟨z,b⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have tp z b i : dot (v (B.A z b)) (P.cov i).pk.val=0 := by
    simpa only [Fin.addCases_left] using (g z b).2.1 0 (Fin.castAdd f i)
  have ty z b i : dot (v (B.A z b)) (y i)=0 := by
    simpa only [Fin.addCases_right] using (g z b).2.1 0 (Fin.natAdd B.q i)
  have HI := AwgnFieldProjection.independent_orthogonal_join E U ei (B.tail_independent j) (fun a b=>jE a b.succ)
  have HW a b : dot (P.W0 a) (H b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (H b)=0)
    (fun b=>by simpa only [H,joinVectors,Fin.addCases_left] using ew a b)
    (fun b=>by simpa only [H,joinVectors,Fin.addCases_right,U] using dw _ (B.am j b.succ) a) b
  have glue x (ex : ∀ a,dot (E a) x=0) (tx : ∀ a,dot (U a) x=0) a : dot (H a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (H a) x=0)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_left] using ex a)
      (fun a=>by simpa only [H,joinVectors,Fin.addCases_right] using tx a) a
  obtain ⟨rates⟩ := (P.cov j).centered P.WL P.frame (B.am j) jz (B.lp j) (B.lm j) (B.lz j)
    (fun u t=>P.iv _ (B.am j u) t)
  have cancel : X.val=(fun u=> -(r*(P.cov j).pk.val u)) :=
    funext fun a=>awgn_add_eq_zero_negative _ _ (opp a)
  obtain ⟨ei',ew',ey',ext,mg,mi,sep,τ,ts,L',time⟩ :=
    history_retained_opposed_calibrated_stage_exact_seven L σ ss X (P.cov j).pk rates Fin.succ
      (fun _=>rfl) ag (B.am j) ai (B.ai j) (fun u d=>Ne.symm (jd d u)) 0 0 K0 sp P.WL P.iw P.iv
      r rp xz jz cancel HI HW (glue _ ej (fun a=>tp j a.succ j)) y jy (fun a b=>glue _ (ey · b) (fun a=>ty j a.succ b) a)
  let D0 : Fin 0→CentroidBlock m := fun a=>Fin.elim0 a
  let E' := joinVectors (Fin.cases (P.cov j).pk.val H) (fun a=>v (D0 a))
  let T := fun a=>v (B.A (I (pick a).1) (pick a).2)
  let Q := joinVectors E' T
  have tE a b : dot (E' a) (T b)=0 := ext _ ((dot_comm _ _).trans (tp _ (pick b).2 j))
    (glue _ (fun a=>kE (pick b).1 a (pick b).2) (fun a=>B.ao j _ (ji _) a.succ (pick b).2)) a
  have qi : CoordinateIndependent Q := AwgnFieldProjection.independent_orthogonal_join _ _ ei' ti tE
  have norm x (ex : ∀ a,dot (E' a) x=0) (tx : ∀ a,dot (T a) x=0) a : dot (Q a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) x=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using ex a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using tx a) a
  have qw a b : dot (P.W0 a) (Q b)=0 := (dot_comm _ _).trans
    (norm _ (fun b=>(dot_comm _ _).trans (ew' a b))
      (fun b=>(dot_comm _ _).trans (dw _ (B.am _ (pick b).2) a)) b)
  exact B.history_covers_full_span I Ii pick P sp y yl (by omega) L' mg mi
    (fun i a=>sep _ (kd i a) (B.dis (I i) j (Ne.symm (ji i)) a)) (fun a=>sep _ (fd a) (B.fa a j))
    qi qw (fun a b=>norm _ (ey' · b) (fun a=>ty _ (pick a).2 b) a)
    (fun i=>norm _ (ext _ (jp i) (glue _ (ek i) (fun a=>tp j a.succ (I i)))) (fun a=>tp _ (pick a).2 (I i)))

end AwgnCompletion

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
