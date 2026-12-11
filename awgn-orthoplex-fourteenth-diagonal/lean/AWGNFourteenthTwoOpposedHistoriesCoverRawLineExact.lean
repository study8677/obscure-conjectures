import AWGNOpposedSampledHistorySponsorsExactClock
import AWGNAlignedHistoricalOpposedCalibratedStageSeven
import AWGNFourteenthHistoryOneCoverGuardLineClosesWithLineage
import AWGNIndependentOrthogonalCons

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.two_opposed_histories_cover_raw_line_exact
    {m n f h a b e h' : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (c z : Fin B.q) (cz : c≠z) (d : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) (rank : ((e+h')+1)+B.k c=6)
    {A : Fin a→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    {M : Fin (b+1)→CentroidBlock m} {D : Fin h'→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M D)
    (time : ∀ t,R'.σ t=L.σ t) (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L P.W0 ω v σ)
    (Y : HistoricalCompactOn (R'.withExactScheduleSix L.σ time) P.W0 ω v σ)
    (a0 : Fin a) (am : ∀ i,A i∈base) (ai : Function.Injective A)
    (mm : ∀ i,M i∈base) (mi : Function.Injective M) (ab : ∀ a b,A a≠M b)
    (af : ∀ i a,B.F i≠A a) (mf : ∀ i a,B.F i≠M a)
    (ac : ∀ i a,B.A c i≠A a) (mc : ∀ i a,B.A c i≠M a)
    (ad : ∀ a,B.D d≠A a) (md : ∀ a,B.D d≠M a)
    (xz : X.weight=0) (yz : Y.weight=0) (r : R) (rp : 0<r)
    (opp : ∀ j,X.val j+r*Y.val j=0)
    (JE : CoordinateIndependent (joinVectors E D))
    (JW : ∀ a b,dot (P.W0 a) (joinVectors E D b)=0)
    (JY : ∀ a b,dot (joinVectors E D a) (y b)=0)
    (JT : ∀ a b,dot (joinVectors E D a) (v (B.A c b))=0)
    (JC : ∀ a,dot (joinVectors E D a) (P.cov c).pk.val=0)
    (JG : ∀ a,dot (joinVectors E D a) (v (B.D d))=0)
    (JH : ∀ a,dot (joinVectors E D a) Y.val=0)
    (hy : ∀ a,dot Y.val (y a)=0)
    (ht : ∀ a,dot Y.val (v (B.A c a))=0)
    (hc : dot Y.val (P.cov c).pk.val=0)
    (hg : dot Y.val (v (B.D d))=0)
    (static : ∀ Stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base)
        s K P.H P.Q P.S P.G P.frame (B.activatesOneSites c d) (B.activatesOneProbes c d),
      ∀ η : Nat→Nat,StrictSteps η→∀ O : HistoricalCompactOn Stage P.W0 ω v η,
        ∀ a,dot (joinVectors E D a) O.val=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  let R0 := R'.withExactScheduleSix L.σ time
  let τ := fun t=>L.σ (σ t)
  have nonzero (x : Fin (n+7)→R) (g : R) (mass : g+coordSize x=1) (gz : g=0) : ∃ j,x j≠0 := by
    apply Classical.byContradiction
    intro no
    have eq0 : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun e=>no ⟨j,e⟩))
    rw [eq0,gz] at mass
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at mass
    grind only
  have nx := nonzero X.val X.weight X.mass xz
  have ny := nonzero Y.val Y.weight Y.mass yz
  have good : 0<dot Y.val Y.val := by
    obtain ⟨j,hj⟩ := ny
    have nn := AwgnFieldProjection.dot_self_nonneg Y.val
    apply Classical.byContradiction
    intro no
    exact hj (AwgnFieldProjection.dot_self_eq_zero Y.val (by grind only) j)
  let U : Fin ((e+h')+1)→Fin (n+7)→R := Fin.cases Y.val (joinVectors E D)
  have ui : CoordinateIndependent U :=
    independent_orthogonal_cons Y.val _ good JE (fun j=>(dot_comm _ _).trans (JH j))
  have eq : X.val=(fun j=> -(r*Y.val j)) :=
    funext (fun j=>awgn_add_eq_zero_negative _ _ (opp j))
  have re := two_prepared_blocks_relative_score (fun t=>P.W (τ t)) (fun t=>Z (τ t)) P.o
    (fun D=>D∈base) (fun t=>s (τ t)) (fun t=>sp (τ t)) K P.S A M mm
    (fun i j=>Ne.symm (ab j i)) (fun t=>L.θ (σ t)) (fun t=>R0.θ (σ t))
    (fun t i=>AwgnFieldToolkit.le_of_lt (R0.tp (σ t) i)) (fun t=>R0.tm (σ t)) X.block Y.block
  obtain ⟨N,Stage,clk⟩ :=
    aligned_historical_heads_opposed_calibrated_stage_seven L R' time σ ss X Y a0 am mm ai mi ab sp r rp
      xz yz eq nx ny ui re
  let T := Fin.addCases (motive:=fun _=>CentroidBlock m) A M
  have mg j : T j∈base := Fin.addCases (motive:=fun j=>T j∈base)
    (fun j=>by simpa only [T,Fin.addCases_left] using am j)
    (fun j=>by simpa only [T,Fin.addCases_right] using mm j) j
  have ti : Function.Injective T := fin_join_injective_disjoint A M ai mi ab
  have sep C (ca : ∀ a,C≠A a) (cm : ∀ a,C≠M a) j : C≠T j :=
    Fin.addCases (motive:=fun j=>C≠T j)
      (fun j=>by simpa only [T,Fin.addCases_left] using ca j)
      (fun j=>by simpa only [T,Fin.addCases_right] using cm j) j
  have glue x (p : dot Y.val x=0) (q : ∀ j,dot (joinVectors E D j) x=0) j : dot (U j) x=0 :=
    Fin.cases (motive:=fun j=>dot (U j) x=0) p q j
  have uw a j : dot (P.W0 a) (U j)=0 :=
    Fin.cases (motive:=fun j=>dot (P.W0 a) (U j)=0) (Y.orthW a) (JW a) j
  have outA i j : A i≠B.activatesOneSites c d j :=
    Fin.addCases (motive:=fun j=>A i≠B.activatesOneSites c d j)
      (fun j=>by simpa only [activatesOneSites,Fin.addCases_left] using Ne.symm (ac j i))
      (fun _=>by simpa only [activatesOneSites,Fin.addCases_right] using Ne.symm (ad i)) j
  have outM i j : M i≠B.activatesOneSites c d j :=
    Fin.addCases (motive:=fun j=>M i≠B.activatesOneSites c d j)
      (fun j=>by simpa only [activatesOneSites,Fin.addCases_left] using Ne.symm (mc j i))
      (fun _=>by simpa only [activatesOneSites,Fin.addCases_right] using Ne.symm (md i)) j
  have eq' : Y.val=(fun j=> -(1* -(Y.val j))) := by funext j;grind only
  exact B.history_one_cover_guard_line_closes_with_lineage c z cz d P K0 sp y yl rank
    Stage mg ti
    (fun i j=>sep _ (af i) (mf i) _) (fun i j=>sep _ (ac i) (mc i) _) (fun j=>sep _ ad md _)
    ui uw (fun a b=>glue _ (hy b) (JY · b) a) (fun a b=>glue _ (ht b) (JT · b) a)
    (glue _ hc JC) (glue _ hg JG) (by
      intro Other η es O φ fs tc a
      let χ := fun t=>φ t+N
      have cs : StrictSteps χ := fun t=>Nat.add_lt_add_right (fs t) N
      have same t : L.σ (σ (χ t))=Other.σ (η t) :=
        (clk (φ t)).symm.trans (tc t).symm
      have p := O.noReturnFromTwoHistoriesOnExactClocks X sp am outA χ cs same Y mm outM χ cs same
        Y.val r 1 rp (by grind only) xz yz eq eq'
      exact glue _ p (static Other η es O) a)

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
