import AWGNAlignedThreeHistoriesCompleteLine
import AWGNFourteenthMixedPairHistoricalCross
import AWGNFourteenthAlignThirdMixedExactClock

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 18000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.three_mixed_histories_line
    {m n f h : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R} (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (I : Fin 3→Fin B.q) (Ii : Function.Injective I)
    (D : Fin 3→Fin B.b) (Di : Function.Injective D)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (z : ∀ i,(P.cov (I i)).pk.weight=0) (r : Fin 3→R) (rp : ∀ i,0<r i)
    (opp : ∀ i j,(P.cov (I i)).pk.val j+r i*v (B.D (D i)) j=0)
    (gg : ∀ i j,i≠j→dot (v (B.D (D i))) (v (B.D (D j)))=0)
    (rank : (B.k (I 0)+B.k (I 1))+B.k (I 2)=3)
    (L : ∀ i,ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (B.activatesOneSites (I i) (D i)) (B.activatesOneProbes (I i) (D i)))
    (time : ∀ i j t,(L i).σ t=(L j).σ t)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : ∀ i,HistoricalCompactOn (L i) P.W0 ω v σ) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  classical
  let C := fun i=>B.activatesOneSites (I i) (D i)
  let E := fun i=>B.activatesOneProbes (I i) (D i)
  let ar := fun i=>B.k (I i)+1
  let next : Fin 3→Fin 3 := fun i=>i+1
  have diff i : i≠next i := (by decide : ∀ i : Fin 3,i≠i+1) i
  have fix i := B.low_one_guard_initial_activation (I i) (I (next i)) (fun e=>diff i (Ii e))
    (D i) P (z i) (r i) (rp i) (opp i) K0 sp y yl
  let M := fun i=>Classical.choice (fix i)
  have ac i j (ne : i≠j) a b : B.A (I i) a≠C j b :=
    Fin.addCases (motive:=fun b=>B.A (I i) a≠C j b)
      (fun b=>by simpa only [C,activatesOneSites,Fin.addCases_left] using B.dis (I i) (I j) (fun e=>ne (Ii e)) a b)
      (fun _=>by simpa only [C,activatesOneSites,Fin.addCases_right] using Ne.symm (B.da (D j) (I i) a)) b
  have dc i j (ne : i≠j) b : B.D (D i)≠C j b :=
    Fin.addCases (motive:=fun b=>B.D (D i)≠C j b)
      (fun b=>by simpa only [C,activatesOneSites,Fin.addCases_left] using B.da (D i) (I j) b)
      (fun _=>by simpa only [C,activatesOneSites,Fin.addCases_right] using fun e=>ne (Di (B.di e))) b
  have sep i j (ne : i≠j) a b : C i a≠C j b :=
    Fin.addCases (motive:=fun a=>C i a≠C j b)
      (fun a=>by simpa only [C,activatesOneSites,Fin.addCases_left] using ac i j ne a b)
      (fun _=>by simpa only [C,activatesOneSites,Fin.addCases_right] using dc i j ne b) a
  have ee i j (ne : i≠j) a b : dot (E i a) (E j b)=0 := by
    refine Fin.addCases (motive:=fun a=>dot (E i a) (E j b)=0) ?_ ?_ a
    · intro a
      refine Fin.addCases (motive:=fun b=>dot (E i (Fin.castAdd 1 a)) (E j b)=0) ?_ ?_ b
      · intro b
        simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_left] using
          B.ao (I i) (I j) (fun e=>ne (Ii e)) a.succ b.succ
      · intro b
        simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_left,Fin.addCases_right] using B.ed (I i) a.succ (D j)
    · intro a
      refine Fin.addCases (motive:=fun b=>dot (E i (Fin.natAdd (B.k (I i)) a)) (E j b)=0) ?_ ?_ b
      · intro b
        simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_right,Fin.addCases_left] using
          (dot_comm _ _).trans (B.ed (I j) b.succ (D i))
      · intro b
        simpa only [E,activatesOneProbes,joinVectors,Fin.addCases_right] using gg i j ne
  have ex i j a : dot (E i a) (X j).val=0 := by
    by_cases h : i=j
    · subst j
      exact (X i).orthE a
    · exact B.mixed_pair_historical_cross P (I i) (D i) (z i) (r i) (rp i) (opp i)
        (L j) σ ss (X j) (ac i j h) (dc i j h) sp a
  have cw : ∀ i j l,dot (P.W0 j) (E i l)=0 := fun i=> (M i).pW
  have cy : ∀ i j l,dot (E i j) (y l)=0 := fun i=> (M i).pY
  have ei : ∀ i,CoordinateIndependent (E i) := fun i=>(M i).pInd
  let J := joinVectors (E 0) (E 1)
  let U := joinVectors J (E 2)
  have mix x (p : ∀ a,dot (E 0 a) x=0) (q : ∀ a,dot (E 1 a) x=0)
      (r : ∀ a,dot (E 2 a) x=0) a : dot (U a) x=0 := by
    have h b : dot (J b) x=0 := Fin.addCases (motive:=fun b=>dot (J b) x=0)
      (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using p b)
      (fun b=>by simpa only [J,joinVectors,Fin.addCases_right] using q b) b
    exact Fin.addCases (motive:=fun a=>dot (U a) x=0)
      (fun a=>by simpa only [U,joinVectors,Fin.addCases_left] using h a)
      (fun a=>by simpa only [U,joinVectors,Fin.addCases_right] using r a) a
  have ui : CoordinateIndependent U := AwgnFieldProjection.independent_orthogonal_join _ _
    (AwgnFieldProjection.independent_orthogonal_join _ _ (ei 0) (ei 1) (ee 0 1 (by decide))) (ei 2)
    (fun a b=>Fin.addCases (motive:=fun a=>dot (J a) (E 2 b)=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using ee 0 2 (by decide) a b)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_right] using ee 1 2 (by decide) a b) a)
  have uw a b : dot (P.W0 a) (U b)=0 := (dot_comm _ _).trans
    (mix _ (fun j=>(dot_comm _ _).trans (cw 0 a j)) (fun j=>(dot_comm _ _).trans (cw 1 a j))
      (fun j=>(dot_comm _ _).trans (cw 2 a j)) b)
  let J' := joinVectors P.W0 U
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have ji' : CoordinateIndependent J' := AwgnFieldProjection.independent_orthogonal_join _ _ geo.1 ui uw
  have len : n+6=n+((ar 0+ar 1)+ar 2) := by dsimp only [ar];omega
  let N := fun a : Fin (n+6)=>J' (Fin.cast len a)
  have ni : CoordinateIndependent N := independent_rows_cast len J' ji'
  have norm x (w : ∀ a,dot (P.W0 a) x=0) (e : ∀ a,dot (U a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (J' a) x=0)
      (fun a=>by simpa only [J',joinVectors,Fin.addCases_left] using w a)
      (fun a=>by simpa only [J',joinVectors,Fin.addCases_right] using e a) (Fin.cast len a)
  exact aligned_three_histories_complete_line ar ar C E L time σ ss X (fun i=>(M i).mem) (fun i=>(M i).inj) sep
    B.F B.fm B.fi (fun f i=>(M i).fdis f) y yl sp P.WL P.iw P.iv (by
      intro i j k ij ik jk
      have cases3 (i : Fin 3) := (by decide : ∀ i : Fin 3,i=0∨i=1∨i=2) i
      rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;> rcases cases3 k with rfl|rfl|rfl <;>
        first | exact (ij rfl).elim | exact (ik rfl).elim | exact (jk rfl).elim | dsimp only [ar];omega)
    ei cw cy ee ex N ni (fun i=>norm _ (X i).orthW (mix _ (ex 0 i) (ex 1 i) (ex 2 i))) (by
      intro i j k _ ik jk Stage η es O a
      have out W (wi : ∀ a,W≠C i a) (wj : ∀ a,W≠C j a) q : W≠Fin.addCases (C i) (C j) q :=
        Fin.addCases (motive:=fun q=>W≠Fin.addCases (C i) (C j) q)
          (fun a=>by simpa only [Fin.addCases_left] using wi a)
          (fun a=>by simpa only [Fin.addCases_right] using wj a) q
      exact B.mixed_pair_historical_cross P (I k) (D k) (z k) (r k) (rp k) (opp k) Stage η es O
        (fun a=>out _ (ac k i (Ne.symm ik) a) (ac k j (Ne.symm jk) a))
        (out _ (dc k i (Ne.symm ik)) (dc k j (Ne.symm jk))) sp a)
    (fun i=>norm _ (fun a=>geo.2.2 _ (B.fm i) _ (yl i) a) (mix _ (cy 0 · i) (cy 1 · i) (cy 2 · i)))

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
