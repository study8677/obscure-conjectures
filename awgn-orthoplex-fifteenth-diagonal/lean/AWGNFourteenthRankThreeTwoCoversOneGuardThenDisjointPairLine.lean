import AWGNFourteenthMixedPairHistoricalCross
import AWGNFourteenthHistoryOneCoverGuardLineClosesWithLineage
import AWGNFourteenthAlignedDisjointGuardActivationSevenResidual
import AWGNAlignedTwoHistoriesOneGuardLine
import AWGNHistoryGuardOppositionWithRetainedHistoryFullSpan
import AWGNFourteenthRankThreeTwoCoversOneGuardThenTriangle

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_two_covers_one_guard_then_disjoint_pair_line {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k : Fin B.q) (ij : i≠j) (ki : k≠i) (kj : k≠j) (d₀ d g : Fin B.b) (gd : g≠d) (d0 : d₀≠d) (g0 : d₀≠g)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : (B.k i+B.k j)+B.k k=3)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (tri : PositiveTripleCancellation (P.cov i).pk.val (P.cov j).pk.val (v (B.D d₀)))
    (ind : CoordinateIndependent (Fin.cases (P.cov j).pk.val (fun _ : Fin 1=>v (B.D d₀))))
    (qy : ∀ a,dot (P.cov j).pk.val (y a)=0) (dy : ∀ a,dot (v (B.D d₀)) (y a)=0)
    (_qk : dot (P.cov j).pk.val (P.cov k).pk.val=0) (_dk : dot (v (B.D d₀)) (P.cov k).pk.val=0)
    (qd : dot (P.cov j).pk.val (v (B.D d))=0) (dd : dot (v (B.D d₀)) (v (B.D d))=0)
    (qg : dot (P.cov j).pk.val (v (B.D g))=0) (dg : dot (v (B.D d₀)) (v (B.D g))=0)
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (entryJoin3 (B.A i) (B.A j) (fun _ : Fin 1=>B.D d₀)) (B.guardTriangleNormals P i j d₀))
    (kz : (P.cov k).pk.weight=0) (r : R) (rp : 0<r)
    (cd : ∀ a,(P.cov k).pk.val a+r*v (B.D d) a=0)
    (gg : dot (v (B.D d)) (v (B.D g))=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  obtain ⟨EI,EW,ext,mem,inj,sep0,_⟩ := B.rank_guard_triple_general_stage P i j ij d₀ iz jz tri ind K0 sp y yl
  let A := entryJoin3 (B.A i) (B.A j) (fun _ : Fin 1=>B.D d₀)
  let E := B.guardTriangleNormals P i j d₀
  let M := B.activatesOneSites k d
  let D := B.activatesOneProbes k d
  let Ps := P.rebase L.σ L.ss
  have sp' t : 0<s (L.σ t) := sp _
  have yl' a b : RealConverges (fun t=>Z (L.σ t) (B.F a) b) (y a b) :=
    limit_along_strict_steps _ _ (yl a b) L.σ L.ss
  obtain ⟨RH⟩ := B.low_one_guard_initial_activation k i ki d Ps kz r rp cd K0 sp' y yl'
  let U := RH.stage
  let La := L.alongSixResidual U.σ U.ss
  let Ra := U.unbaseSixResidual (fr:=P.frame) L.σ L.ss
  have time t : Ra.σ t=La.σ t := rfl
  let Ra' := Ra.withExactScheduleSix La.σ time
  obtain ⟨δ,ds,⟨X'⟩,⟨Y⟩⟩ := two_histories_compact_on_common_tail La Ra' P.WL
    mem inj RH.mem RH.inj sp ω v P.iw P.iv
  let geo z b := simplex_family_compact_pair_geometry (fun u=>B.k u+1) P.W P.W0 P.WL Z P.o (fun D=>D∈base)
    B.A B.am B.dis B.F B.fm B.fi B.fa s K P.H P.Q P.S P.G P.frame ω v B.az B.l B.lp B.lz
    (fun _ : Fin 1=>⟨z,b⟩) id (fun t=>Nat.lt_succ_self t) (fun u=>(P.cov u).pk) y yl P.iw P.iv
  have MC z a b : dot (v (B.A z a)) (P.cov b).pk.val=0 := by
    simpa only [Fin.addCases_left] using (geo z a).2.1 0 (Fin.castAdd f b)
  have MY z a b : dot (v (B.A z a)) (y b)=0 := by
    simpa only [Fin.addCases_right] using (geo z a).2.1 0 (Fin.natAdd B.q b)
  have eqd a : dot (E a) (v (B.D d))=0 := ext _ qd dd (fun t=>B.ed i t.succ d) (fun t=>B.ed j t.succ d) a
  have eg a : dot (E a) (v (B.D g))=0 := ext _ qg dg (fun t=>B.ed i t.succ g) (fun t=>B.ed j t.succ g) a
  have kt a b : dot (E a) (v (B.A k b))=0 := ext _
    ((dot_comm _ _).trans (MC k b j)) ((dot_comm _ _).trans (B.ed k b d₀))
    (fun t=>B.ao i k (Ne.symm ki) t.succ b) (fun t=>B.ao j k (Ne.symm kj) t.succ b) a
  have ey a b : dot (E a) (y b)=0 := ext _ (qy b) (dy b) (fun t=>MY i t.succ b) (fun t=>MY j t.succ b) a
  have ED a b : dot (E a) (D b)=0 := Fin.addCases (motive:=fun b=>dot (E a) (D b)=0)
    (fun b=>by simpa only [D,activatesOneProbes,joinVectors,Fin.addCases_left] using kt a b.succ)
    (fun _=>by simpa only [D,activatesOneProbes,joinVectors,Fin.addCases_right] using eqd a) b
  have dg' a : dot (D a) (v (B.D g))=0 := Fin.addCases (motive:=fun a=>dot (D a) (v (B.D g))=0)
    (fun a=>by simpa only [D,activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed k a.succ g)
    (fun _=>by simpa only [D,activatesOneProbes,joinVectors,Fin.addCases_right] using gg) a
  have ap U (uk : ∀ a,U≠B.A k a) (ud : U≠B.D d) b : U≠M b :=
    Fin.addCases (motive:=fun b=>U≠M b)
      (fun b=>by simpa only [M,activatesOneSites,Fin.addCases_left] using uk b)
      (fun _=>by simpa only [M,activatesOneSites,Fin.addCases_right] using ud) b
  have aa U (ui : ∀ a,U≠B.A i a) (uj : ∀ a,U≠B.A j a) (u0 : U≠B.D d₀) a : U≠A a := sep0 U ui uj u0 a
  have idM t b : B.A i t≠M b := ap _ (B.dis i k (Ne.symm ki) t) (Ne.symm (B.da d i t)) b
  have jdM t b : B.A j t≠M b := ap _ (B.dis j k (Ne.symm kj) t) (Ne.symm (B.da d j t)) b
  have zeroM b : B.D d₀≠M b := ap _ (B.da d₀ k) (fun e=>d0 (B.di e)) b
  have kA t a : B.A k t≠A a := aa _ (B.dis k i ki t) (B.dis k j kj t) (Ne.symm (B.da d₀ k t)) a
  have dA a : B.D d≠A a := aa _ (B.da d i) (B.da d j) (fun e=>d0 (B.di e.symm)) a
  have gA a : B.D g≠A a := aa _ (B.da g i) (B.da g j) (fun e=>g0 (B.di e.symm)) a
  have gM b : B.D g≠M b := ap _ (B.da g k) (fun e=>gd (B.di e)) b
  have ma b a : M b≠A a :=
    aa _ (fun t=>Ne.symm (idM t b)) (fun t=>Ne.symm (jdM t b)) (Ne.symm (zeroM b)) a
  have fd a := aa _ (B.fa a i) (B.fa a j) (Ne.symm (B.df d₀ a))
  have xD := B.mixed_pair_historical_cross P k d kz r rp cd La δ ds X' kA dA sp
  have yE := B.guard_triangle_historical_cross P i j d₀ iz jz tri Ra' δ ds Y idM jdM zeroM sp
  let J := joinVectors E D
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ EI RH.pInd ED
  have JW a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun b=>by simp only [J,joinVectors,Fin.addCases_left];exact EW a b)
    (fun b=>by simp only [J,joinVectors,Fin.addCases_right];exact RH.pW a b) b
  have JY a b : dot (J a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using ey a b)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using RH.pY a b) a
  have JX a : dot (J a) X'.val=0 := Fin.addCases (motive:=fun a=>dot (J a) X'.val=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using X'.orthE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using xD a) a
  have JZ a : dot (J a) Y.val=0 := Fin.addCases (motive:=fun a=>dot (J a) Y.val=0)
    (fun a=>by simp only [J,joinVectors,Fin.addCases_left];exact yE a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using Y.orthE a) a
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have gW a : dot (P.W0 a) (v (B.D g))=0 := geo.2.1 _ (B.dm g) _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm g)) a
  let WJ := joinVectors P.W0 J
  have WI := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 Ji JW
  have len : n+6=n+((B.k i+B.k j+1+1)+(B.k k+1)) := by omega
  let N := fun a : Fin (n+6)=>WJ (Fin.cast len a)
  have ni := independent_rows_cast len WJ WI
  have norm z (w : ∀ a,dot (P.W0 a) z=0) (j : ∀ a,dot (J a) z=0) a : dot (N a) z=0 :=
    Fin.addCases (motive:=fun a=>dot (WJ a) z=0)
      (fun a=>by simpa only [WJ,joinVectors,Fin.addCases_left] using w a)
      (fun a=>by simpa only [WJ,joinVectors,Fin.addCases_right] using j a) (Fin.cast len a)
  have gn a : dot (J a) (v (B.D g))=0 := Fin.addCases (motive:=fun a=>dot (J a) (v (B.D g))=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using eg a)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using dg' a) a
  have di : CoordinateIndependent (fun _ : Fin 1=>v (B.D g)) :=
    independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd (fun _=>g) (fun _ _ _=>Subsingleton.elim _ _)
  have dn : ∃ a,v (B.D g) a≠0 := by
    apply Classical.byContradiction
    intro no
    have zz a : v (B.D g) a=0 := Classical.byContradiction (fun h=>no ⟨a,h⟩)
    have e := di (fun _=>1) (fun a=>by
      change AwgnFieldProjection.finSum (fun _ : Fin 1=>(1:R)*v (B.D g) a)=0
      simp only [zz a,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]) 0
    grind only
  have gp : 0<dot (v (B.D g)) (v (B.D g)) := by
    obtain ⟨a,an⟩ := dn
    have nn := AwgnFieldProjection.dot_self_nonneg (v (B.D g))
    apply Classical.byContradiction
    intro no
    exact an (AwgnFieldProjection.dot_self_eq_zero (v (B.D g)) (by grind only) a)
  rcases aligned_two_histories_one_guard_line La Ra time δ ds X' Y (B.D g) (B.dm g)
    mem RH.mem (fun a b=>Ne.symm (ma b a)) gA gM sp B.F B.fm B.fi fd RH.fdis (B.df g) y yl N ni
    (norm _ X'.orthW JX) (norm _ Y.orthW JZ) (norm _ gW gn)
    (fun a=>norm _ (fun b=>geo.2.2 _ (B.fm a) _ (yl a) b) (JY · a))
    (B.dz g ▸ P.iw _ (B.dm g)) (P.iv _ (B.dm g)) dn with win|⟨a,az,t,tp,rel,ext,fy⟩
  · exact Or.inl win
  · apply Or.inr
    have gy a : dot (v (B.D g)) (y a)=0 := (fy a).1
    rcases (by decide : ∀ a : Fin 2,a=0∨a=1) a with h0|h1
    · subst a
      have nc t : Ra'.σ t=La.σ t := rfl
      have hrel : X'.val=(fun a=> -(t*v (B.D g) a)) :=
        funext (fun a=>awgn_add_eq_zero_negative _ _ (rel a))
      exact history_guard_opposition_with_retained_history_full_span La Ra' nc δ ds X' Y
        (B.D g) (B.dm g) (B.dz g) gA gM mem inj RH.mem RH.inj (by omega) ma
        B.F B.fm B.fi fd RH.fdis (fun a=>Ne.symm (B.df g a)) y yl K0 sp P.WL P.iw P.iv
        t tp az hrel (by omega) EI EW ey eg gy gp ED (fun b=>(dot_comm _ _).trans (dg' b))
        RH.pInd RH.pW RH.pY yE (ext 1 (by decide)).1 (by
          intro L' η es XX a
          let W := appendReservedOwner A (B.D g)
          have away U (ua : ∀ a,U≠A a) (ug : U≠B.D g) b : U≠W b :=
            Fin.addCases (motive:=fun b=>U≠W b)
              (fun b=>by simpa only [W,append_reserved_owner_left] using ua b)
              (fun _=>by simpa only [W,append_reserved_owner_right] using ug) b
          exact B.mixed_pair_historical_cross P k d kz r rp cd L' η es XX
            (fun t=>away _ (kA t) (Ne.symm (B.da g k t))) (away _ dA (fun e=>gd (B.di e.symm))) sp a)
    · subst a
      have nc t : La.σ t=Ra'.σ t := rfl
      let AX : HistoricalCompactOn (La.withExactScheduleSix Ra'.σ nc) P.W0 ω v δ := X'
      have hrel : Y.val=(fun a=> -(t*v (B.D g) a)) :=
        funext (fun a=>awgn_add_eq_zero_negative _ _ (rel a))
      exact history_guard_opposition_with_retained_history_full_span Ra' La nc δ ds Y AX
        (B.D g) (B.dm g) (B.dz g) gM gA RH.mem RH.inj mem inj (by omega) (fun a b=>Ne.symm (ma b a))
        B.F B.fm B.fi RH.fdis fd (fun a=>Ne.symm (B.df g a)) y yl K0 sp P.WL P.iw P.iv
        t tp az hrel (by omega) RH.pInd RH.pW RH.pY dg' gy gp
        (fun a b=>(dot_comm _ _).trans (ED b a)) (fun b=>(dot_comm _ _).trans (eg b))
        EI EW ey xD (ext 0 (by decide)).1 (by
          intro L' η es XX a
          let W := appendReservedOwner M (B.D g)
          have away U (ua : ∀ a,U≠M a) (ug : U≠B.D g) b : U≠W b :=
            Fin.addCases (motive:=fun b=>U≠W b)
              (fun b=>by simpa only [W,append_reserved_owner_left] using ua b)
              (fun _=>by simpa only [W,append_reserved_owner_right] using ug) b
          exact B.guard_triangle_historical_cross P i j d₀ iz jz tri L' η es XX
            (fun t=>away _ (idM t) (Ne.symm (B.da g i t)))
            (fun t=>away _ (jdM t) (Ne.symm (B.da g j t)))
            (away _ zeroM (fun e=>g0 (B.di e))) sp a)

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
