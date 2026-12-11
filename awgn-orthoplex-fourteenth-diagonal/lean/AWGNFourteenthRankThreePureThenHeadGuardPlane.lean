import AWGNFourteenthHistoryCoversPlaneWithSelectedGuards
import AWGNFourteenthHistoryOneCoverGuardLineClosesWithLineage
import AWGNPreparedGuardSponsorRay
import AWGNFourteenthRankFourPureThenHeadGuardLineCloses

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_pure_then_head_guard_plane {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k : Fin B.q) (ki : k≠i) (kj : k≠j) (d : Fin B.b) (G : Fin 2→Fin B.b) (Gi : Function.Injective G) (gd : ∀ a,G a≠d)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : (B.k i+B.k j)+B.k k=3)
    (H : FourteenthOpposedInitialBlendSevenResidual B i j P y)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn ((H.stageAfter sp 0).castSites (by omega :
      (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)) P.W0 ω v σ)
    (xz : X.weight=0) (u : R) (up : 0<u) (opp : ∀ a,X.val a+u*v (B.D d) a=0)
    (qg : ∀ z,dot (P.cov j).pk.val (v (B.D z))=0)
    (gk : dot (v (B.D d)) (P.cov k).pk.val=0)
    (gg : ∀ a,dot (v (B.D d)) (v (B.D (G a)))=0)
    (gy : ∀ a,dot (v (B.D d)) (y a)=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    ∃ (J : Nat)
      (L' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (appendReservedOwner (fun a=>B.opposedSites i j (Fin.cast (by omega :
          (B.k i+B.k j+1)+1=(B.k i+1)+(B.k j+1)) a)) (B.D d))
        (joinVectors (B.opposedProbes i j (P.cov j).pk.val) (fun _ : Fin 1=>v (B.D d)))),
      (∀ t,L'.σ t=((H.stageAfter sp 0).castSites (by omega : (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)).σ (σ (t+J))) ∧
      ∃ δ : Nat→Nat,∃ _ds : StrictSteps δ,∃ Y : HistoricalCompactOn L' P.W0 ω v δ,
        let p : Fin 2→Fin (n+7)→R := Fin.cases Y.val (fun _ : Fin 1=>(P.cov k).pk.val)
        let w : Fin 2→R := Fin.cases Y.weight (fun _ : Fin 1=>(P.cov k).pk.weight)
        let V : Fin (2+(2+f))→Fin (n+7)→R := Fin.addCases p (Fin.addCases (fun a=>v (B.D (G a))) y)
        let wt : Fin (2+(2+f))→R := Fin.addCases w (Fin.addCases (fun _ : Fin 2=>(0:R)) (fun _ : Fin f=>1))
        ∃ (a : Nat) (I : Fin (a+1)→Fin (2+(2+f))) (c : Fin (a+1)→R),
          1≤a ∧ a≤2 ∧ Function.Injective I ∧ (∀ i,wt (I i)=0) ∧ (∀ i,0<c i) ∧
          coordinates (fun i=>V (I i)) c=(fun _=>0) ∧
          (∀ j,CoordinateIndependent (fun i=>V (I (omitFamilyIndex j i)))) ∧
          (∀ j,(∀ i,I i≠j)→∀ i,dot (V (I i)) (V j)=0) ∧
          (a=2→∀ j,(∀ i,I i≠j)→0<wt j ∧ V j=(fun _=>0)) := by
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
  have eg (d' : Fin B.b) a : dot (E a) (v (B.D d'))=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (v (B.D d'))=0) (qg d')
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.D d'))=0)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d')
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d') a) a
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
  obtain ⟨J,act,time⟩ := X.activateRemainingGuardOnSampledBaseSeven ss P.WL K0 sp mem inj
    H.pInd H.pW D (B.dm d) da (B.dz d) dp (eg d) u up xz cancel P.iw P.iv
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
  let geo z b := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun _ : Fin 1=>⟨z,b⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
  have tp z b a : dot (v (B.A z b)) (P.cov a).pk.val=0 := by
    simpa only [Fin.addCases_left] using (geo z b).2.1 0 (Fin.castAdd f a)
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have WD a : dot (P.W0 a) (v D)=0 := geom.2.1 _ (B.dm d) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm d)) a
  have eRaw z (zi : z≠i) (zj : z≠j) a b : dot (E a) (v (B.A z b))=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (v (B.A z b))=0) ((dot_comm _ _).trans (tp z b j))
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.A z b))=0)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao i z (Ne.symm zi) a.succ b)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao j z (Ne.symm zj) a.succ b) a) a
  have mix (y : Fin (n+7)→R) (e : ∀ a,dot (E a) y=0) (g : dot (v D) y=0) a : dot (E' a) y=0 :=
    Fin.addCases (motive:=fun a=>dot (E' a) y=0)
      (fun a=>by simpa only [E',joinVectors,Fin.addCases_left] using e a)
      (fun _=>by simpa only [E',joinVectors,Fin.addCases_right] using g) a
  have wi := AwgnFieldProjection.independent_orthogonal_join E (fun _ : Fin 1=>v D) H.pInd di (fun a _=>eg d a)
  have ww a b : dot (P.W0 a) (E' b)=0 := (dot_comm _ _).trans
    (mix _ (fun b=>(dot_comm _ _).trans (H.pW a b)) ((dot_comm _ _).trans (WD a)) b)
  let I : Fin 1→Fin B.q := fun _=>k
  let pick : Fin (B.k k)→Sigma (fun a : Fin 1=>Fin (B.k (I a)+1)) := fun a=>⟨0,a.succ⟩
  have Ii : Function.Injective I := fun _ _ _=>Subsingleton.elim _ _
  let T (a : Fin (B.k k)) := v (B.A k a.succ)
  let Q := joinVectors E' T
  have qi := AwgnFieldProjection.independent_orthogonal_join E' T wi (B.tail_independent k)
    (fun a b=>mix _ (fun c=>eRaw k ki kj c b.succ) ((dot_comm _ _).trans (B.ed k b.succ d)) a)
  have wn U (um : U∈base) a : dot (P.W0 a) (v U)=0 := geom.2.1 _ um _ _
    (fun _=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ um) a
  have qw a b : dot (P.W0 a) (Q b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using ww a b)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right,T] using wn _ (B.am k b.succ) a) b
  have lift z (ex : ∀ a,dot (E' a) z=0) (tx : ∀ a,dot (T a) z=0) a : dot (Q a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) z=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using ex a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using tx a) a
  have ty a b : dot (T a) (y b)=0 := by
    simpa only [T,Fin.addCases_right] using (geo k a.succ).2.1 0 (Fin.natAdd B.q b)
  have qy a b : dot (Q a) (y b)=0 := lift _ (mix _ (H.pY · b) (gy b)) (ty · b) a
  have qc a : dot (Q a) (P.cov k).pk.val=0 :=
    lift _ (mix _ (fun a=>H.pOther a k ki kj) gk) (fun a=>tp k a.succ k) a
  have qg' a b : dot (Q a) (v (B.D (G b)))=0 :=
    lift _ (mix _ (eg (G b)) (gg b)) (fun a=>B.ed k a.succ (G b)) a
  have fd a := sep _ (B.fa a i) (B.fa a j) (Ne.symm (B.df d a))
  have kd a := sep _ (B.dis k i ki a) (B.dis k j kj a) (Ne.symm (B.da d k a))
  have gd' a := sep _ (B.da (G a) i) (B.da (G a) j) (fun e=>gd a (B.di e))
  rcases B.history_covers_plane_with_selected_guards I Ii pick P sp y yl (by omega) L' m' i'
    (fun _=>kd) fd G Gi gd' qi qw qy (fun _=>qc) qg' with win|⟨δ,ds,Y,next⟩
  · exact Or.inl (by simpa only [show 2+(2+f)-2=2+f by omega] using win)
  · exact Or.inr ⟨J,L',(fun t=>by change τ (act.σ t)=_;rw [time]),δ,ds,Y,next⟩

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
