import AWGNPurePairThreeSpaceShortTriangle
import AWGNFourteenthRankThreePureThenHeadTwoGuardsLine
import AWGNFourteenthRankThreeOneCoverTwoGuardsThenDisjointPurePair
import AWGNTwoEntryThreeGuardSpaceTetrahedron
import AWGNFourteenthHistoryAndDisjointSelectedGuardFullSpan
import AWGNFourteenthHistoryAbsorbsAllGuardsOneRetainedFullSpan
import AWGNFourteenthHistoryCoversThreeSpaceWithSelectedGuards
import AWGNFourteenthOpposedBlendHistoricalStage
import AWGNFourteenthBothGuardsSecondaryPlane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 23000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_initial_pure_pair_secondary_triangle {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j : Fin B.q) (ij : i≠j)
    (k : Fin B.q) (ki : k≠i) (kj : k≠j) (hb : B.b=3)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (rank : (B.k i+B.k j)+B.k k=3)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*(P.cov j).pk.val a=0)
    (qg : ∀ d,dot (P.cov j).pk.val (v (B.D d))=0) :
    ∀ (H : FourteenthOpposedInitialBlendSevenResidual B i j P y)
      (σ : Nat→Nat),∀ (_ss : AwgnBisection.StrictSteps σ),
      ∀ (X : HistoricalCompactOn ((H.stageAfter sp 0).castSites (by omega :
        (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1)) P.W0 ω v σ),
      ∀ (J : Fin 3→Fin (2+(B.b+f))), Function.Injective J → ∀ c : Fin 3→R,(∀ a,0<c a) →
        let p : Fin 2→Fin (n+7)→R := Fin.cases X.val (fun _ : Fin 1=>(P.cov k).pk.val)
        let w : Fin 2→R := Fin.cases X.weight (fun _ : Fin 1=>(P.cov k).pk.weight)
        let V : Fin (2+(B.b+f))→Fin (n+7)→R := Fin.addCases p (Fin.addCases (fun d=>v (B.D d)) y)
        let wgt : Fin (2+(B.b+f))→R := Fin.addCases w (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
        (∀ i,wgt (J i)=0) → coordinates (fun i=>V (J i)) c=(fun _=>0) →
        (∀ j,CoordinateIndependent (fun i=>V (J (omitFamilyIndex j i)))) →
        (∀ j,(∀ i,J i≠j)→∀ i,dot (V (J i)) (V j)=0) →
          Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
        Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
        Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  intro H σ ss X J Ji c cp p w V wt zw cz bas ort
  let A := B.opposedSites i j
  let q := (P.cov j).pk.val
  let E := B.opposedProbes i j q
  let L := H.stageAfter sp 0
  have ar : (B.k i+1)+(B.k j+1)=(B.k i+B.k j+1)+1 := by omega
  let Ac := fun a : Fin ((B.k i+B.k j+1)+1)=>A (Fin.cast ar.symm a)
  let Lc := L.castSites ar
  have mem a : Ac a∈base := H.mem _
  have inj : Function.Injective Ac := fun _ _ h=>Fin.ext (congrArg (fun a : Fin ((B.k i+1)+(B.k j+1))=>a.val) (H.inj h))
  have ac z (zi : z≠i) (zj : z≠j) a b : B.A z a≠Ac b :=
    Fin.addCases (motive:=fun b=>B.A z a≠A b)
      (fun a=>by simpa only [A,opposedSites,Fin.addCases_left] using B.dis z i zi _ a)
      (fun a=>by simpa only [A,opposedSites,Fin.addCases_right] using B.dis z j zj _ a) (Fin.cast ar.symm b)
  have fa a b : B.F a≠Ac b := H.fdis a _
  have core z b : dot (v (B.A z b)) (P.cov j).pk.val=0 := by
    have G := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun _ : Fin 1=>⟨z,b⟩) id (fun t=>Nat.lt_succ_self t) (fun i=>(P.cov i).pk) y yl P.iw P.iv
    simpa only [Fin.addCases_left] using G.2.1 0 (Fin.castAdd f j)
  have EqRaw z (iz : i≠z) (jz : j≠z) a b : dot (E a) (v (B.A z b))=0 := by
    refine Fin.cases (motive:=fun a=>dot (E a) (v (B.A z b))=0)
      ((dot_comm _ _).trans (core z b)) ?_ a
    intro a
    exact Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.A z b))=0)
      (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ao i z iz a.succ b)
      (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ao j z jz a.succ b) a
  have da d b : B.D d≠Ac b := Fin.addCases (motive:=fun b=>B.D d≠A b)
    (fun a=>by simpa only [A,opposedSites,Fin.addCases_left] using B.da d i a)
    (fun a=>by simpa only [A,opposedSites,Fin.addCases_right] using B.da d j a) (Fin.cast ar.symm b)
  have eg d a : dot (E a) (v (B.D d))=0 :=
    Fin.cases (motive:=fun a=>dot (E a) (v (B.D d))=0) (qg d)
      (fun a=>Fin.addCases (motive:=fun a=>dot (E a.succ) (v (B.D d))=0)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed i a.succ d)
        (fun a=>by simpa only [E,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed j a.succ d) a) a
  let T (a : Fin (B.k k)) := v (B.A k a.succ)
  let Q := joinVectors E T
  have qi : CoordinateIndependent Q :=
    AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd (B.tail_independent k) (fun a b=>EqRaw k (Ne.symm ki) (Ne.symm kj) a b.succ)
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have wd U (um : U∈base) a : dot (P.W0 a) (v U)=0 := geom.2.1 _ um _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ um) a
  have qw a b : dot (P.W0 a) (Q b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (Q b)=0)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using H.pW a b)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right,T] using wd _ (B.am k b.succ) a) b
  let N₀ := joinVectors P.W0 Q
  have N₀i := AwgnFieldProjection.independent_orthogonal_join _ _ geom.1 qi qw
  have len : n+4=n+((B.k i+B.k j+1)+B.k k) := by omega
  let N (a : Fin (n+4)) := N₀ (Fin.cast len a)
  have Ni := independent_rows_cast len N₀ N₀i
  have qlift z (ez : ∀ i,dot (E i) z=0) (tz : ∀ i,dot (T i) z=0) a : dot (Q a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) z=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using ez a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using tz a) a
  have norm z (w : ∀ i,dot (P.W0 i) z=0) (q : ∀ i,dot (Q i) z=0) a : dot (N a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (N₀ a) z=0)
      (fun a=>by simpa only [N₀,joinVectors,Fin.addCases_left] using w a)
      (fun a=>by simpa only [N₀,joinVectors,Fin.addCases_right] using q a) (Fin.cast len a)
  have xt (a : Fin (B.k k)) : dot (T a) X.val=0 :=
    X.orthogonalPositiveCore (B.A k) (B.am k) (B.az k) (ac k ki kj) (B.l k) (B.lp k) (B.lz k) a.succ
  have coreOwn (a : Fin (B.k k+1)) : dot (v (B.A k a)) (P.cov k).pk.val=0 := by
    have G := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
      B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
      (fun _ : Fin 1=>⟨k,a⟩) id (fun t=>Nat.lt_succ_self t) (fun u=>(P.cov u).pk) y yl P.iw P.iv
    simpa only [Fin.addCases_left] using G.2.1 0 (Fin.castAdd f k)
  have NM a b : dot (N a) (p b)=0 := Fin.cases (motive:=fun b=>dot (N a) (p b)=0)
    (norm _ X.orthW (qlift _ X.orthE xt) a)
    (fun _=>norm _ (P.cov k).pk.Wval (qlift _ (fun a=>H.pOther a k ki kj) (fun a=>coreOwn a.succ)) a) b
  have NG a b : dot (N a) (v (B.D b))=0 :=
    norm _ (wd _ (B.dm b)) (qlift _ (eg b) (fun a=>B.ed k a.succ b)) a
  obtain ⟨t,d,e,g,de,dg,eg',tz,r,rp,rel,mz,yy,gd,ge⟩ :=
    pure_pair_three_space_short_triangle hb N Ni p (fun d=>v (B.D d)) w y NM NG B.dd J Ji c cp zw cz bas ort
  let G : Fin 2→Fin B.b := twoRetainedOwners d e
  have Gi : Function.Injective G := twoRetainedOwners_injective de
  have gout a : G a≠g := Fin.cases (motive:=fun a=>G a≠g) dg (fun _=>eg') a
  have gg a : dot (v (B.D (G a))) (v (B.D g))=0 :=
    Fin.cases (motive:=fun a=>dot (v (B.D (G a))) (v (B.D g))=0) gd (fun _=>ge) a
  have gy a b : dot (v (B.D (G a))) (y b)=0 :=
    Fin.cases (motive:=fun a=>dot (v (B.D (G a))) (y b)=0) (yy b).1 (fun _=>(yy b).2) a
  rcases (by decide : ∀ a : Fin 2,a=0∨a=1) t with rfl|rfl
  · have gk a : dot (v (B.D (G a))) (P.cov k).pk.val=0 :=
      Fin.cases (motive:=fun a=>dot (v (B.D (G a))) (P.cov k).pk.val=0)
        (mz 1 (by decide)).1 (fun _=>(mz 1 (by decide)).2) a
    exact B.rank_three_pure_then_head_two_guards_with_cover_guard_line i j k ki kj G Gi g gout
      P K0 sp y yl rank H σ ss X tz r rp rel iz jz u up ab qg gk gg gy
  · have Gj a : dot (v (B.D (G a))) (P.cov j).pk.val=0 := (dot_comm _ _).trans (qg (G a))
    have Gi' a : dot (v (B.D (G a))) (P.cov i).pk.val=0 := by
      have q := congrArg (dot (v (B.D (G a)))) (funext (fun t=>awgn_add_eq_zero_negative _ _ (ab t)))
      have h : (fun t=> -(u*(P.cov j).pk.val t)) = (fun t=> (-u)*(P.cov j).pk.val t) :=
        funext (fun t=>by grind only)
      rw [h,dot_scale_right_real,Gj,AwgnFieldToolkit.mul_zero] at q
      exact q
    obtain ⟨R'⟩ := B.low_some_guards_initial_activation k i ki G Gi P tz r rp rel Gi' K0 sp y yl gy
    obtain ⟨η,es,⟨Y⟩⟩ := R'.stage.compactOn_some P.WL R'.mem R'.inj sp ω v P.iw P.iv
    rcases B.rank_three_one_cover_two_guards_then_disjoint_pure_pair k i i j ki kj ij G Gi g gout P y yl R'
      K0 sp (by omega) η es Y tz r rp rel gg Gi' Gj gy iz jz u up ab (qg g) with win|win
    · exact Or.inl win
    · exact Or.inr (Or.inr win)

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
