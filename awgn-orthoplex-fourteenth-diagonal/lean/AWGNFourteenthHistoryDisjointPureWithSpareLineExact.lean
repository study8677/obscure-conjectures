import AWGNFourteenthAlignedHistoriesWithSpareLineCompleteExact
import AWGNFourteenthOpposedBlendHistoricalStage

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_disjoint_pure_with_spare_line_exact
    {m n f h a e : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (k l : Fin B.q) (kl : k≠l) (g : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (rank : e+(B.k k+B.k l+1)=6)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (mem : ∀ a,A a∈base) (inj : Function.Injective A)
    (fd : ∀ u a,B.F u≠A a) (kA : ∀ u a,B.A k u≠A a) (lA : ∀ u a,B.A l u≠A a)
    (gA : ∀ a,B.D g≠A a)
    (EI : CoordinateIndependent E) (EW : ∀ a b,dot (P.W0 a) (E b)=0)
    (ey : ∀ a b,dot (E a) (y b)=0)
    (kt : ∀ a b,dot (E a) (v (B.A k b))=0) (lt : ∀ a b,dot (E a) (v (B.A l b))=0)
    (ep : ∀ a,dot (E a) (P.cov l).pk.val=0)
    (eg : ∀ a,dot (E a) (v (B.D g))=0)
    (kz : (P.cov k).pk.weight=0) (lz : (P.cov l).pk.weight=0) (r : R) (rp : 0<r)
    (cd : ∀ a,(P.cov k).pk.val a+r*(P.cov l).pk.val a=0)
    (qg : dot (P.cov l).pk.val (v (B.D g))=0)
    (oldCross : ∀ (Stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (B.opposedSites k l) (B.opposedProbes k l (P.cov l).pk.val)),
      ∀ (δ : Nat→Nat),StrictSteps δ → ∀ Y : HistoricalCompactOn Stage P.W0 ω v δ,
      ∀ χ : Nat→Nat,StrictSteps χ→(∀ t,L.σ (χ t)=Stage.σ (δ t))→∀ a,dot (E a) Y.val=0)
    (endCross : ∀ (Stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (appendReservedOwner (B.opposedSites k l) (B.D g))
        (joinVectors (B.opposedProbes k l (P.cov l).pk.val) (fun _ : Fin 1=>v (B.D g)))),
      ∀ (δ : Nat→Nat),StrictSteps δ → ∀ Y : HistoricalCompactOn Stage P.W0 ω v δ,
      ∀ χ : Nat→Nat,StrictSteps χ→(∀ t,L.σ (χ t)=Stage.σ (δ t))→∀ a,dot (E a) Y.val=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  let M := B.opposedSites k l
  let D := B.opposedProbes k l (P.cov l).pk.val
  let Ps := P.rebase L.σ L.ss
  have sp' t : 0<s (L.σ t) := sp _
  have yl' a b : RealConverges (fun t=>Z (L.σ t) (B.F a) b) (y a b) :=
    limit_along_strict_steps _ _ (yl a b) L.σ L.ss
  obtain ⟨RH⟩ := B.pair_opposed_initial_blend k l kl Ps kz lz r rp cd K0 sp' y yl'
  let U := RH.stageAfter sp' 0
  let La := L.alongSixResidual U.σ U.ss
  let Ra := U.unbaseSixResidual (fr:=P.frame) L.σ L.ss
  have time t : Ra.σ t=La.σ t := rfl
  let Ra' := Ra.withExactScheduleSix La.σ time
  obtain ⟨δ,ds,⟨X'⟩,⟨Y⟩⟩ := two_histories_compact_on_common_tail La Ra' P.WL
    mem inj RH.mem RH.inj sp ω v P.iw P.iv
  have ED a b : dot (E a) (D b)=0 := Fin.cases (motive:=fun b=>dot (E a) (D b)=0) (ep a)
    (fun b=>Fin.addCases (motive:=fun b=>dot (E a) (D b.succ)=0)
      (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using kt a b.succ)
      (fun b=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using lt a b.succ) b) b
  have dg a : dot (D a) (v (B.D g))=0 := Fin.cases (motive:=fun a=>dot (D a) (v (B.D g))=0) qg
    (fun a=>Fin.addCases (motive:=fun a=>dot (D a.succ) (v (B.D g))=0)
      (fun a=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_left] using B.ed k a.succ g)
      (fun a=>by simpa only [D,opposedProbes,Fin.cases_succ,joinVectors,Fin.addCases_right] using B.ed l a.succ g) a) a
  have apart C (ck : ∀ a,C≠B.A k a) (cl : ∀ a,C≠B.A l a) b : C≠M b :=
    Fin.addCases (motive:=fun b=>C≠M b)
      (fun b=>by simpa only [M,opposedSites,Fin.addCases_left] using ck b)
      (fun b=>by simpa only [M,opposedSites,Fin.addCases_right] using cl b) b
  have ma b a : M b≠A a := Ne.symm (apart _ (fun b=>Ne.symm (kA b a)) (fun b=>Ne.symm (lA b a)) b)
  have xD := historical_compact_orthogonal_to_opposed_simplex_probes_seven B P La δ ds X' k l kA lA
    kz lz r rp cd sp
  let χ := fun t=>U.σ (δ t)
  have hs := strict_steps_compose_sequences U.σ δ U.ss ds
  exact B.aligned_histories_with_spare_line_complete_exact g P K0 sp y yl rank La Ra time δ ds X' Y
    mem inj RH.mem RH.inj ma fd RH.fdis gA (apart _ (B.da g k) (B.da g l))
    EI EW ey RH.pInd RH.pW RH.pY ED eg dg xD (oldCross Ra' δ ds Y χ hs (fun _=>rfl)) (by
      intro Stage η es V _ _ _
      let M' := appendReservedOwner A (B.D g)
      have sep C (ca : ∀ a,C≠A a) (cg : C≠B.D g) b : C≠M' b :=
        Fin.addCases (motive:=fun b=>C≠M' b)
          (fun a=>by simpa only [M',append_reserved_owner_left] using ca a)
          (fun _=>by simpa only [M',append_reserved_owner_right] using cg) b
      exact historical_compact_orthogonal_to_opposed_simplex_probes_seven B P Stage η es V k l
        (fun a=>sep _ (kA a) (Ne.symm (B.da g k a)))
        (fun a=>sep _ (lA a) (Ne.symm (B.da g l a))) kz lz r rp cd sp)
    (fun Stage η es V ζ zs clk=>endCross Stage η es V (fun t=>χ (ζ t))
      (strict_steps_compose_sequences χ ζ hs zs) clk)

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
