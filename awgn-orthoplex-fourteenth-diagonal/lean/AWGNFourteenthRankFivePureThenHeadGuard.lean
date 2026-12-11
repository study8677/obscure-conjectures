import AWGNFourteenthRankFivePurePairGuardLine
import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthOneGuardHistoryGuardOpposed
import AWGNFourteenthHistoryCoversFullSpan

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 22000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_five_pure_then_head_guard {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k l : Fin B.q) (ki : k≠i) (kj : k≠j) (li : l≠i) (lj : l≠j) (kl : k≠l)
    (d : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : (B.k i+B.k j)+(B.k k+B.k l)=5)
    (H : FourteenthOpposedInitialBlendSevenResidual B i j P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn ((H.stageAfter sp 0).castSites (by omega :
      (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)) P.W0 ω v σ)
    (xz : X.weight=0) (u : R) (up : 0<u) (opp : ∀ a,X.val a+u*v (B.D d) a=0)
    (qg : dot (P.cov j).pk.val (v (B.D d))=0)
    (gk : dot (v (B.D d)) (P.cov k).pk.val=0)
    (gl : dot (v (B.D d)) (P.cov l).pk.val=0)
    (gy : ∀ a,dot (v (B.D d)) (y a)=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  let A := B.opposedSites i j
  let E := B.opposedProbes i j (P.cov j).pk.val
  let L := H.stageAfter sp 0
  have ar : (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1 := by omega
  let Ac := fun a : Fin ((B.k i+B.k j+1)+1)=>A (Fin.cast ar.symm a)
  let Lc := L.castSites ar
  have mem a : Ac a∈base := H.mem _
  have inj : Function.Injective Ac := fun _ _ h=>Fin.ext (congrArg (fun a : Fin ((B.k i+1)+(B.k j+1))=>a.val) (H.inj h))
  let D := B.D d
  have da a : D≠Ac a := Fin.addCases (motive:=fun a=>D≠A a)
    (fun a=>by simpa only [A,D,opposedSites,Fin.addCases_left] using B.da d i a)
    (fun a=>by simpa only [A,D,opposedSites,Fin.addCases_right] using B.da d j a) (Fin.cast ar.symm a)
  have eg a : dot (E a) (v D)=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (v D)=0) qg
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v D)=0)
        (fun a=>by simpa only [E,D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
        (fun a=>by simpa only [E,D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d) a) a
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
  obtain ⟨_J,act,_at⟩ := X.activateRemainingGuardOnSampledBaseSeven ss P.WL K0 sp mem inj
    H.pInd H.pW D (B.dm d) da (B.dz d) dp eg u up xz cancel P.iw P.iv
  let τ := fun t=>Lc.σ (σ t)
  have ts : StrictSteps τ := strict_steps_compose_sequences Lc.σ σ Lc.ss ss
  let L' := act.unbaseSixResidual (fr:=P.frame) τ ts
  let E' := joinVectors E (fun _ : Fin 1=>v D)
  let A' := appendReservedOwner Ac D
  have m' a : A' a∈base := Fin.addCases (motive:=fun a=>A' a∈base)
    (fun a=>by simpa only [A',append_reserved_owner_left] using mem a)
    (fun _=>by simpa only [A',append_reserved_owner_right] using B.dm d) a
  have i' : Function.Injective A' := append_reserved_owner_injective Ac D inj (fun a=>Ne.symm (da a))
  have sep U (ui : ∀ a,U≠B.A i a) (uj : ∀ a,U≠B.A j a) (ud : U≠D) b : U≠A' b := by
    refine Fin.addCases (motive:=fun b=>U≠A' b) ?_ ?_ b
    · intro b
      rw [show A' (Fin.castAdd 1 b)=A (Fin.cast ar.symm b) by
        simp only [A',append_reserved_owner_left,Ac]]
      exact Fin.addCases (motive:=fun b=>U≠A b)
        (fun a=>by simpa only [A,opposedSites,Fin.addCases_left] using ui a)
        (fun a=>by simpa only [A,opposedSites,Fin.addCases_right] using uj a) (Fin.cast ar.symm b)
    · exact fun _=>by simpa only [A',append_reserved_owner_right] using ud
  let I := twoRetainedOwners k l
  let pick := twoRetainedTailPick B.k k l
  have Ii := twoRetainedOwners_injective kl
  have hi a : I a≠i := Fin.cases (motive:=fun a=>I a≠i) ki (fun _=>li) a
  have hj a : I a≠j := Fin.cases (motive:=fun a=>I a≠j) kj (fun _=>lj) a
  have ti := B.two_retained_tail_pick_independent k l kl
  let T := fun a=>v (B.A (I (pick a).1) (pick a).2)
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
  have et a b : dot (E a) (T b)=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (T b)=0) ((dot_comm _ _).trans (tp b j))
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (T b)=0)
        (fun a=>by simpa only [E,T,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using
          (B.ao i (I (pick b).1) (Ne.symm (hi _)) a.succ (pick b).2))
        (fun a=>by simpa only [E,T,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using
          (B.ao j (I (pick b).1) (Ne.symm (hj _)) a.succ (pick b).2)) a) a
  have et' a b : dot (E' a) (T b)=0 :=
    Fin.addCases (motive:=fun a=>dot (E' a) (T b)=0)
      (fun a=>by simpa only [E',joinVectors,Fin.addCases_left] using et a b)
      (fun _=>by simpa only [E',T,joinVectors,Fin.addCases_right,D] using
        (dot_comm _ _).trans (B.ed _ (pick b).2 d)) a
  have qI : CoordinateIndependent Q := AwgnFieldProjection.independent_orthogonal_join _ _
    (AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd di (fun a _=>eg a)) ti et'
  have mix (z : Fin (n+7)→R) (ez : ∀ a,dot (E a) z=0) (dz : dot (v D) z=0)
      (tz : ∀ a,dot (T a) z=0) a : dot (Q a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) z=0)
      (fun a=>Fin.addCases (motive:=fun a=>dot (Q (Fin.castAdd (B.k k+B.k l) a)) z=0)
        (fun a=>by simpa only [Q,E',joinVectors,Fin.addCases_left] using ez a)
        (fun _=>by simpa only [Q,E',joinVectors,Fin.addCases_left,Fin.addCases_right] using dz) a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using tz a) a
  have qw a b : dot (P.W0 a) (Q b)=0 := (dot_comm _ _).trans
    (mix _ (fun b=>(dot_comm _ _).trans (H.pW a b)) ((dot_comm _ _).trans (normal _ (B.dm d) a))
      (fun b=>(dot_comm _ _).trans (normal _ (B.am _ (pick b).2) a)) b)
  have qy a b : dot (Q a) (y b)=0 := mix _ (H.pY · b) (gy b) (ty · b) a
  have pg a : dot (v D) (P.cov (I a)).pk.val=0 :=
    Fin.cases (motive:=fun a=>dot (v D) (P.cov (I a)).pk.val=0) gk (fun _=>gl) a
  have qp a b : dot (Q b) (P.cov (I a)).pk.val=0 :=
    mix _ (fun b=>H.pOther b (I a) (hi a) (hj a)) (pg a) (tp · (I a)) b
  exact B.history_covers_full_span I Ii pick P sp y yl (by omega) L' m' i'
    (fun a u=>sep _ (B.dis (I a) i (hi a) u) (B.dis (I a) j (hj a) u) (Ne.symm (B.da d _ u)))
    (fun a=>sep _ (B.fa a i) (B.fa a j) (Ne.symm (B.df d a))) qI qw qy qp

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
