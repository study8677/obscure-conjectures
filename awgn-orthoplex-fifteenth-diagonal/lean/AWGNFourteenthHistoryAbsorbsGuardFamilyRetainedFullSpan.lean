import AWGNFourteenthRankFivePureThenHeadGuard
import AWGNFourteenthHistoryOneCoverOpposedWithRetainedFullSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 25000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_absorbs_guard_family_retained_full_span {m n f h a e b q : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (I : Fin q→Fin B.q) (Ii : Function.Injective I) (d : Fin B.b)
    (pick : Fin b→Sigma (fun i : Fin q=>Fin (B.k (I i)+1)))
    (ti : CoordinateIndependent (fun a=>v (B.A (I (pick a).1) (pick a).2)))
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : e+b=6)
    {A : Fin a→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (ag : ∀ a,A a∈base) (ai : Function.Injective A)
    (fd : ∀ u a,B.F u≠A a) (ld : ∀ i u a,B.A (I i) u≠A a) (da : ∀ a,B.D d≠A a)
    (ei : CoordinateIndependent E) (ew : ∀ a b,dot (P.W0 a) (E b)=0)
    (ey : ∀ a b,dot (E a) (y b)=0)
    (er : ∀ i a b,dot (E a) (v (B.A (I i) b))=0)
    (ep : ∀ i a,dot (E a) (P.cov (I i)).pk.val=0)
    (eg : ∀ a,dot (E a) (v (B.D d))=0)
    (gp : ∀ i,dot (v (B.D d)) (P.cov (I i)).pk.val=0)
    (gy : ∀ a,dot (v (B.D d)) (y a)=0)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (xz : X.weight=0) (u : R) (up : 0<u) (opp : ∀ a,X.val a+u*v (B.D d) a=0) :
    Nonempty (DependentSizedSubtargetWitness (q+1) (fun D=>D∈base) Z B.F ((q+1)+f)) := by
  let D := B.D d
  have di : CoordinateIndependent (fun _ : Fin 1=>v D) :=
    independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd (fun _=>d) (fun _ _ _=>Subsingleton.elim _ _)
  have dp : 0<dot (v D) (v D) := by
    have non := AwgnFieldProjection.dot_self_nonneg (v D)
    apply Classical.byContradiction
    intro no
    have zz := AwgnFieldProjection.dot_self_eq_zero (v D) (by grind only)
    have e := di (fun _=>1) (fun a=>by
      change AwgnFieldProjection.finSum (fun _ : Fin 1=>(1:R)*v D a)=0
      simp only [zz a,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]) 0
    grind only
  have cancel : X.val=(fun a=> -(u*v D a)) :=
    funext fun a=>awgn_add_eq_zero_negative _ _ (opp a)
  obtain ⟨_J,act,_at⟩ := X.activateRemainingGuardOnSampledBaseSeven ss P.WL K0 sp ag ai
    ei ew D (B.dm d) da (B.dz d) dp eg u up xz cancel P.iw P.iv
  let τ := fun t=>L.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences L.σ σ L.ss ss
  let L' := act.unbaseSixResidual (fr:=P.frame) τ ts
  let E' := joinVectors E (fun _ : Fin 1=>v D)
  let A' := appendReservedOwner A D
  have m' a : A' a∈base := Fin.addCases (motive:=fun a=>A' a∈base)
    (fun a=>by simpa only [A',append_reserved_owner_left] using ag a)
    (fun _=>by simpa only [A',append_reserved_owner_right] using B.dm d) a
  have i' : Function.Injective A' := append_reserved_owner_injective A D ai (fun a=>Ne.symm (da a))
  have sep U (ua : ∀ a,U≠A a) (ud : U≠D) b : U≠A' b :=
    Fin.addCases (motive:=fun b=>U≠A' b)
      (fun b=>by simpa only [A',append_reserved_owner_left] using ua b)
      (fun _=>by simpa only [A',append_reserved_owner_right] using ud) b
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
  have mix (x : Fin (n+7)→R) (ex : ∀ a,dot (E a) x=0) (dx : dot (v D) x=0) a : dot (E' a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (E' a) x=0)
      (fun a=>by simpa only [E',joinVectors,Fin.addCases_left] using ex a)
      (fun _=>by simpa only [E',joinVectors,Fin.addCases_right] using dx) a
  have qw0 a b : dot (P.W0 a) (E' b)=0 := (dot_comm _ _).trans
    (mix _ (fun b=>(dot_comm _ _).trans (ew a b)) ((dot_comm _ _).trans (normal _ (B.dm d) a)) b)
  have lift x (ex : ∀ a,dot (E' a) x=0) (tx : ∀ a,dot (T a) x=0) a : dot (Q a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) x=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using ex a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using tx a) a
  have qi : CoordinateIndependent Q := AwgnFieldProjection.independent_orthogonal_join _ _
    (AwgnFieldProjection.independent_orthogonal_join _ _ ei di (fun a _=>eg a)) ti
    (fun a b=>mix _ (fun a=>er (pick b).1 a (pick b).2) ((dot_comm _ _).trans (B.ed _ (pick b).2 d)) a)
  have qw a b : dot (P.W0 a) (Q b)=0 := (dot_comm _ _).trans
    (lift _ (fun b=>(dot_comm _ _).trans (qw0 a b))
      (fun b=>(dot_comm _ _).trans (normal _ (B.am _ (pick b).2) a)) b)
  exact B.history_covers_full_span I Ii pick P sp y yl (by omega) L' m' i'
    (fun i u=>sep _ (ld i u) (Ne.symm (B.da d _ u)))
    (fun a=>sep _ (fd a) (Ne.symm (B.df d a))) qi qw
    (fun a b=>lift _ (mix _ (ey · b) (gy b)) (ty · b) a)
    (fun i=>lift _ (mix _ (ep i) (gp i)) (tp · (I i)))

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
