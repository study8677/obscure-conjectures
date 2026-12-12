import AWGNFourteenthHistoryCoversFullSpan
import AWGNHistoricalCompactSelectedGuardsActivationSeven
import AWGNFourteenthBothGuardsSecondaryPlane
import AWGNFourteenthHistoryOneCoverOpposedWithRetainedFullSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 25000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_absorbs_selected_guard_family_retained_full_span {m n f h a e b q r : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (I : Fin q→Fin B.q) (Ii : Function.Injective I) (G : Fin r→Fin B.b) (Gi : Function.Injective G)
    (pick : Fin b→Sigma (fun i : Fin q=>Fin (B.k (I i)+1)))
    (ti : CoordinateIndependent (fun a=>v (B.A (I (pick a).1) (pick a).2)))
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : e+r+b=7)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ag : ∀ a,A a∈base) (ai : Function.Injective A)
    (fd : ∀ u a,B.F u≠A a) (ld : ∀ i u a,B.A (I i) u≠A a) (da : ∀ d a,B.D (G d)≠A a)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (P.W0 a) (E b)=0)
    (ey : ∀ a b,dot (E a) (y b)=0)
    (er : ∀ i a b,dot (E a) (v (B.A (I i) b))=0)
    (ep : ∀ i a,dot (E a) (P.cov (I i)).pk.val=0)
    (eg : ∀ a d,dot (E a) (v (B.D (G d)))=0)
    (gp : ∀ d i,dot (v (B.D (G d))) (P.cov (I i)).pk.val=0)
    (gy : ∀ d a,dot (v (B.D (G d))) (y a)=0)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (xz : X.weight=0) (u : Fin r→R) (up : ∀ i,0<u i)
    (opp : X.val=(fun a=> -(AwgnFieldProjection.coordinates (fun d=>v (B.D (G d))) u a))) :
    Nonempty (DependentSizedSubtargetWitness (q+1) (fun D=>D∈base) Z B.F ((q+1)+f)) := by
  let D := fun d=>B.D (G d)
  have di : CoordinateIndependent (fun d=>v (D d)) := independent_injective_owner_subframe _ B.dd G Gi
  have din : Function.Injective D := fun _ _ e=>Gi (B.di e)
  obtain ⟨_,act,_⟩ := X.activateSelectedGuardsSeven ss P.WL K0 sp ag ai ei ew D
    (fun d=>B.dm (G d)) da (fun d=>B.dz (G d)) di din eg u up xz opp P.iw P.iv
  let E' := joinVectors E (fun d=>v (D d))
  let A' := Fin.addCases (motive:=fun _=>CentroidBlock m) A D
  have len : (a+1)+r=(a+r)+1 := by omega
  let L' := act.castSites len
  have m' a : A' a∈base := Fin.addCases (motive:=fun a=>A' a∈base)
    (fun a=>by simpa only [A',Fin.addCases_left] using ag a)
    (fun d=>by simpa only [A',Fin.addCases_right,D] using B.dm (G d)) a
  have i' : Function.Injective A' := fin_join_injective_disjoint A D ai din (fun a d=>Ne.symm (da d a))
  have sep U (ua : ∀ a,U≠A a) (ud : ∀ d,U≠D d) b : U≠A' b :=
    Fin.addCases (motive:=fun b=>U≠A' b)
      (fun b=>by simpa only [A',Fin.addCases_left] using ua b)
      (fun d=>by simpa only [A',Fin.addCases_right] using ud d) b
  let T := fun b=>v (B.A (I (pick b).1) (pick b).2)
  let Q := joinVectors E' T
  have geom := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun a=>⟨I (pick a).1,(pick a).2⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have tp a b : dot (T a) (P.cov b).pk.val=0 := by
    simpa only [T,Fin.addCases_left] using geom.2.1 a (Fin.castAdd f b)
  have ty a b : dot (T a) (y b)=0 := by
    simpa only [T,Fin.addCases_right] using geom.2.1 a (Fin.natAdd B.q b)
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have normal U (ug : U∈base) a : dot (P.W0 a) (v U)=0 := geo.2.1 _ ug _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ ug) a
  have mix (x : Fin (n+7)→R) (ex : ∀ a,dot (E a) x=0) (dx : ∀ d,dot (v (D d)) x=0) a : dot (E' a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (E' a) x=0)
      (fun a=>by simpa only [E',joinVectors,Fin.addCases_left] using ex a)
      (fun d=>by simpa only [E',joinVectors,Fin.addCases_right] using dx d) a
  have qw0 a b : dot (P.W0 a) (E' b)=0 := (dot_comm _ _).trans
    (mix _ (fun b=>(dot_comm _ _).trans (ew a b)) (fun d=>(dot_comm _ _).trans (normal _ (B.dm (G d)) a)) b)
  have lift x (ex : ∀ a,dot (E' a) x=0) (tx : ∀ a,dot (T a) x=0) a : dot (Q a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) x=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using ex a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using tx a) a
  have qi : CoordinateIndependent Q := AwgnFieldProjection.independent_orthogonal_join _ _
    (AwgnFieldProjection.independent_orthogonal_join _ _ ei di eg) ti
    (fun a b=>mix _ (fun a=>er (pick b).1 a (pick b).2) (fun d=>(dot_comm _ _).trans (B.ed _ (pick b).2 (G d))) a)
  have qw a b : dot (P.W0 a) (Q b)=0 := (dot_comm _ _).trans
    (lift _ (fun b=>(dot_comm _ _).trans (qw0 a b))
      (fun b=>(dot_comm _ _).trans (normal _ (B.am _ (pick b).2) a)) b)
  exact B.history_covers_full_span I Ii pick P sp y yl (by omega) L' (fun a=>m' (Fin.cast len.symm a))
    (fun _ _ h=>Fin.ext (congrArg (fun t : Fin ((a+1)+r)=>t.val) (i' h)))
    (fun i u l=>sep _ (ld i u) (fun d=>Ne.symm (B.da (G d) _ u)) (Fin.cast len.symm l))
    (fun a b=>sep _ (fd a) (fun d=>Ne.symm (B.df (G d) a)) (Fin.cast len.symm b)) qi qw
    (fun a b=>lift _ (mix _ (ey · b) (gy · b)) (ty · b) a)
    (fun i=>lift _ (mix _ (ep i) (gp · i)) (tp · (I i)))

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
