import AWGNHistoryGuardOppositionWithRetainedHistoryFullSpanExactClock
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
theorem FourteenthLowFamilyLabelsSevenResidual.aligned_histories_with_spare_line_complete_exact
    {m n f h a b e h' : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (g : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) (rank : e+h'=6)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    {M : Fin (b+1)→CentroidBlock m} {D : Fin h'→Fin (n+7)→R}
    (La : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (Ra : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M D)
    (time : ∀ t,Ra.σ t=La.σ t)
    (δ : Nat→Nat) (ds : StrictSteps δ) (X' : HistoricalCompactOn La P.W0 ω v δ)
    (Y : HistoricalCompactOn (Ra.withExactScheduleSix La.σ time) P.W0 ω v δ)
    (mem : ∀ a,A a∈base) (inj : Function.Injective A)
    (rmem : ∀ a,M a∈base) (rinj : Function.Injective M) (ma : ∀ a b,M a≠A b)
    (fd : ∀ u a,B.F u≠A a) (rf : ∀ u a,B.F u≠M a)
    (gA : ∀ a,B.D g≠A a) (gM : ∀ a,B.D g≠M a)
    (EI : CoordinateIndependent E) (EW : ∀ a b,dot (P.W0 a) (E b)=0) (ey : ∀ a b,dot (E a) (y b)=0)
    (DI : CoordinateIndependent D) (DW : ∀ a b,dot (P.W0 a) (D b)=0) (dy : ∀ a b,dot (D a) (y b)=0)
    (ED : ∀ a b,dot (E a) (D b)=0)
    (eg : ∀ a,dot (E a) (v (B.D g))=0) (dg' : ∀ a,dot (D a) (v (B.D g))=0)
    (xD : ∀ a,dot (D a) X'.val=0) (yE : ∀ a,dot (E a) Y.val=0)
    (rightCross : ∀ Stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (appendReservedOwner A (B.D g)) (joinVectors E (fun _ : Fin 1=>v (B.D g))),
      ∀ (η : Nat→Nat),StrictSteps η→∀ Z' : HistoricalCompactOn Stage P.W0 ω v η,
      ∀ χ : Nat→Nat,StrictSteps χ→(∀ t,La.σ (δ (χ t))=Stage.σ (η t))→∀ a,dot (D a) Z'.val=0)
    (leftCross : ∀ Stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (appendReservedOwner M (B.D g)) (joinVectors D (fun _ : Fin 1=>v (B.D g))),
      ∀ (η : Nat→Nat),StrictSteps η→∀ Z' : HistoricalCompactOn Stage P.W0 ω v η,
      ∀ χ : Nat→Nat,StrictSteps χ→(∀ t,La.σ (δ (χ t))=Stage.σ (η t))→∀ a,dot (E a) Z'.val=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  let Ra' := Ra.withExactScheduleSix La.σ time
  let J := joinVectors E D
  have Ji : CoordinateIndependent J := AwgnFieldProjection.independent_orthogonal_join _ _ EI DI ED
  have JW a b : dot (P.W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (P.W0 a) (J b)=0)
    (fun b=>by simp only [J,joinVectors,Fin.addCases_left];exact EW a b)
    (fun b=>by simp only [J,joinVectors,Fin.addCases_right];exact DW a b) b
  have JY a b : dot (J a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (J a) (y b)=0)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using ey a b)
    (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using dy a b) a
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
  have len : n+6=n+(e+h') := by omega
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
    mem rmem (fun a b=>Ne.symm (ma b a)) gA gM sp B.F B.fm B.fi fd rf (B.df g) y yl N ni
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
      exact history_guard_opposition_with_retained_history_full_span_exact_clock La Ra' nc δ ds X' Y
        (B.D g) (B.dm g) (B.dz g) gA gM mem inj rmem rinj (by omega) ma
        B.F B.fm B.fi fd rf (fun a=>Ne.symm (B.df g a)) y yl K0 sp P.WL P.iw P.iv
        t tp az hrel (by omega) EI EW ey eg gy gp ED (fun b=>(dot_comm _ _).trans (dg' b))
        DI DW dy yE (ext 1 (by decide)).1 (fun Stage η es XX χ hs clk=>rightCross Stage η es XX χ hs clk)
    · subst a
      have nc t : La.σ t=Ra'.σ t := rfl
      let AX : HistoricalCompactOn (La.withExactScheduleSix Ra'.σ nc) P.W0 ω v δ := X'
      have hrel : Y.val=(fun a=> -(t*v (B.D g) a)) :=
        funext (fun a=>awgn_add_eq_zero_negative _ _ (rel a))
      exact history_guard_opposition_with_retained_history_full_span_exact_clock Ra' La nc δ ds Y AX
        (B.D g) (B.dm g) (B.dz g) gM gA rmem rinj mem inj (by omega) (fun a b=>Ne.symm (ma b a))
        B.F B.fm B.fi rf fd (fun a=>Ne.symm (B.df g a)) y yl K0 sp P.WL P.iw P.iv
        t tp az hrel (by omega) DI DW dy dg' gy gp
        (fun a b=>(dot_comm _ _).trans (ED b a)) (fun b=>(dot_comm _ _).trans (eg b))
        EI EW ey xD (ext 0 (by decide)).1
        (fun Stage η es XX χ hs clk=>leftCross Stage η es XX χ hs clk)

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
