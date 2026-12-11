import AWGNSampledHistorySponsorExactClock
import AWGNRetainedHistoryTransportExact
import AWGNFourteenthAlignedHistoriesWithCoverLineCompleteExact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 19000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.history_absorbs_raw_retained_cover_line_exact
    {m n f h a b e h' : Nat} {base : List (CentroidBlock m)} {ω : CentroidBlock m→R}
    {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) (c : Fin B.q) (d : Fin B.b)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) (rank : ((e+1)+h')+B.k c=6)
    {A : Fin (a+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    {M : Fin (b+1)→CentroidBlock m} {D : Fin h'→Fin (n+7)→R}
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (R' : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame M D)
    (time : ∀ t,R'.σ t=L.σ t) (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L P.W0 ω v σ)
    (Y : HistoricalCompactOn (R'.withExactScheduleSix L.σ time) P.W0 ω v σ)
    (mem : ∀ a,A a∈base) (inj : Function.Injective A)
    (rmem : ∀ a,M a∈base) (rinj : Function.Injective M) (ma : ∀ a b,M a≠A b)
    (fd : ∀ u a,B.F u≠A a) (rf : ∀ u a,B.F u≠M a)
    (cA : ∀ u a,B.A c u≠A a) (cM : ∀ u a,B.A c u≠M a)
    (da : ∀ a,B.D d≠A a) (dm : ∀ a,B.D d≠M a)
    (EI : CoordinateIndependent E) (EW : ∀ a b,dot (P.W0 a) (E b)=0) (ey : ∀ a b,dot (E a) (y b)=0)
    (DI : CoordinateIndependent D) (DW : ∀ a b,dot (P.W0 a) (D b)=0) (dy : ∀ a b,dot (D a) (y b)=0)
    (ED : ∀ a b,dot (E a) (D b)=0) (gd : ∀ a,dot (v (B.D d)) (D a)=0)
    (ec : ∀ a,dot (E a) (P.cov c).pk.val=0) (dc : ∀ a,dot (D a) (P.cov c).pk.val=0)
    (et : ∀ a (u : Fin (B.k c)),dot (E a) (v (B.A c u.succ))=0)
    (dt : ∀ a (u : Fin (B.k c)),dot (D a) (v (B.A c u.succ))=0)
    (eg : ∀ a,dot (E a) (v (B.D d))=0)
    (gc : dot (v (B.D d)) (P.cov c).pk.val=0) (gy : ∀ a,dot (v (B.D d)) (y a)=0)
    (yE : ∀ a,dot (E a) Y.val=0) (yg : dot (v (B.D d)) Y.val=0)
    (xz : X.weight=0) (u : R) (up : 0<u) (opp : ∀ a,X.val a+u*v (B.D d) a=0)
    (cross : ∀ Stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
        (Fin.addCases A (fun _ : Fin 1=>B.D d)) (joinVectors E (fun _ : Fin 1=>v (B.D d))),
      ∀ (η : Nat→Nat),StrictSteps η→∀ Z' : HistoricalCompactOn Stage P.W0 ω v η,∀ a,dot (D a) Z'.val=0)
    (rightCross : ∀ Stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (entryJoin3 (Fin.addCases A (fun _ : Fin 1=>B.D d)) (B.A c) (fun i : Fin 0=>Fin.elim0 i))
      (joinVectors (Fin.cases (P.cov c).pk.val
        (joinVectors (joinVectors E (fun _ : Fin 1=>v (B.D d))) (fun i : Fin (B.k c)=>v (B.A c i.succ))))
        (fun i : Fin 0=>v (Fin.elim0 i))),
      ∀ (η : Nat→Nat),StrictSteps η→∀ Z' : HistoricalCompactOn Stage P.W0 ω v η,∀ a,dot (D a) Z'.val=0)
    (leftCross : ∀ Stage : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
      (entryJoin3 M (B.A c) (fun i : Fin 0=>Fin.elim0 i))
      (joinVectors (Fin.cases (P.cov c).pk.val (joinVectors D (fun i : Fin (B.k c)=>v (B.A c i.succ))))
        (fun i : Fin 0=>v (Fin.elim0 i))),
      ∀ (η : Nat→Nat),StrictSteps η→∀ Z' : HistoricalCompactOn Stage P.W0 ω v η,∀ a,dot (E a) Z'.val=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  let D0 : Fin 1→CentroidBlock m := fun _=>B.D d
  have di : CoordinateIndependent (fun a=>v (D0 a)) :=
    independent_injective_owner_subframe _ B.dd (fun _=>d) (fun _ _ _=>Subsingleton.elim _ _)
  have cancel : X.val=(fun a=> -(u*v (B.D d) a)) :=
    funext (fun a=>awgn_add_eq_zero_negative _ _ (opp a))
  have op : X.val=(fun a=> -(coordinates (fun j=>v (D0 j)) (fun _=>u) a)) := by
    simpa only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
      AwgnFieldToolkit.add_zero] using cancel
  obtain ⟨J,L',clk⟩ := X.activateSelectedGuardsSeven ss P.WL K0 sp mem inj EI EW
    D0 (fun _=>B.dm d) (fun _=>da) (fun _=>B.dz d) di (fun _ _ _=>Subsingleton.elim _ _)
    (fun a _=>eg a) (fun _=>u) (fun _=>up) xz op P.iw P.iv
  let τ := fun t=>t+J
  have ts : StrictSteps τ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let R0 := R'.withExactScheduleSix L.σ time
  let R1 := R0.alongSixResidual (fun t=>σ (τ t)) (strict_steps_compose_sequences σ τ ss ts)
  have tm t : R1.σ t=L'.σ t := (clk t).symm
  let A' := Fin.addCases (motive:=fun _=>CentroidBlock m) A D0
  let E' := joinVectors E (fun j=>v (D0 j))
  have mg a : A' a∈base := Fin.addCases (motive:=fun a=>A' a∈base)
    (fun a=>by simpa only [A',Fin.addCases_left] using mem a)
    (fun _=>by simpa only [A',D0,Fin.addCases_right] using B.dm d) a
  have mi : Function.Injective A' := fin_join_injective_disjoint A D0 inj
    (fun _ _ _=>Subsingleton.elim _ _) (fun a _=>Ne.symm (da a))
  obtain ⟨δ,ds,⟨X'⟩⟩ := L'.compactOn_some P.WL mg mi sp ω v P.iw P.iv
  obtain ⟨Y',yy,_⟩ := Y.alignRetainedAfterExactStage L' R0 τ ss ts clk δ ds
  let Y'' : HistoricalCompactOn (R1.withExactScheduleSix L'.σ tm) P.W0 ω v δ := Y'
  have y'' : Y''.val=Y.val := yy
  have sep C (ca : ∀ a,C≠A a) (cd : C≠B.D d) a : C≠A' a :=
    Fin.addCases (motive:=fun a=>C≠A' a)
      (fun a=>by simpa only [A',Fin.addCases_left] using ca a)
      (fun _=>by simpa only [A',D0,Fin.addCases_right] using cd) a
  have ei := AwgnFieldProjection.independent_orthogonal_join _ _ EI di (fun a _=>eg a)
  have mix x (e : ∀ a,dot (E a) x=0) (g : dot (v (B.D d)) x=0) a : dot (E' a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (E' a) x=0)
      (fun a=>by simpa only [E',joinVectors,Fin.addCases_left] using e a)
      (fun _=>by simpa only [E',D0,joinVectors,Fin.addCases_right] using g) a
  have geo := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame
  have gw a : dot (P.W0 a) (v (B.D d))=0 := geo.2.1 _ (B.dm d) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ (B.dm d)) a
  have ew a b : dot (P.W0 a) (E' b)=0 := (dot_comm _ _).trans
    (mix _ (fun t=>(dot_comm _ _).trans (EW a t)) ((dot_comm _ _).trans (gw a)) b)
  exact B.aligned_histories_with_cover_line_complete_exact c P K0 sp y yl rank L' R1 tm δ ds X' Y''
    mg mi rmem rinj (fun a=>sep _ (ma a) (Ne.symm (dm a))) (fun a=>sep _ (fd a) (Ne.symm (B.df d a))) rf
    (fun a=>sep _ (cA a) (Ne.symm (B.da d c a))) cM ei ew (fun a b=>mix _ (ey · b) (gy b) a) DI DW dy
    (fun a b=>mix _ (ED · b) (gd b) a) (mix _ ec gc) dc
    (fun a u=>mix _ (et · u) ((dot_comm _ _).trans (B.ed c u.succ d)) a) dt
    (cross L' δ ds X') (fun a=>by rw [y''];exact mix _ yE yg a) (by
      intro Stage η es XX _ _ _
      exact rightCross Stage η es XX) (by
      intro Stage η es XX χ hs tc a
      let N := entryJoin3 M (B.A c) (fun i : Fin 0=>Fin.elim0 i)
      have apart U (um : ∀ a,U≠M a) (uc : ∀ a,U≠B.A c a) b : U≠N b :=
        Fin.addCases (motive:=fun b=>U≠N b)
          (fun b=>Fin.addCases (motive:=fun b=>U≠N (Fin.castAdd 0 b))
            (fun b=>by simpa only [N,entryJoin3_left] using um b)
            (fun b=>by simpa only [N,entryJoin3_middle] using uc b) b)
          (fun b=>Fin.elim0 b) b
      let χ' := fun t=>δ (χ t)+J
      have hs' : StrictSteps χ' := fun t=>Nat.add_lt_add_right ((strict_steps_compose_sequences δ χ ds hs) t) J
      have clock t : L.σ (σ (χ' t))=Stage.σ (η t) := (clk (δ (χ t))).symm.trans (tc t)
      have h := XX.noReturnFromHistoryOnExactClock X sp mem
        (fun a=>apart _ (fun b=>Ne.symm (ma b a)) (fun b=>Ne.symm (cA b a))) χ' hs' clock
        (v (B.D d)) u up xz cancel (XX.polar _ (B.dm d) (apart _ dm (B.da d c)) (B.dz d))
      exact mix XX.val (leftCross Stage η es XX) h a)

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
