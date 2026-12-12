import AWGNFourteenthLowSomeGuardsInitialActivation
import AWGNAlignedTwoHistoryArbitraryArityNoSparePlaneSeven
import AWGNFourteenthLastDisjointTerminalSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 27000000 in
theorem historical_compact_orthogonal_opposed_guard_family_seven {m n f h a k b : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (A : Fin a→CentroidBlock m) (E : Fin k→Fin (n+7)→R)
    (L : ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E)
    (σ : Nat→Nat) (ss : StrictSteps σ) (X : HistoricalCompactOn L P.W0 ω v σ)
    (j : Fin B.q) (l : Fin b→Fin B.b) (jdis : ∀ a b,B.A j a≠A b) (ldis : ∀ k a,B.D (l k)≠A a)
    (jz : (P.cov j).pk.weight=0)
    (r : Fin b→R) (rp : ∀ k,0<r k) (rel : (P.cov j).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (l k))) r u)))
    (sp : ∀ t,0<s t) :
    ∀ b,dot (B.activatesSomeProbes j l b) X.val=0 := by
  let ρ := fun t=>L.σ (σ t)
  have rs : StrictSteps ρ := strict_steps_compose_sequences L.σ σ L.ss ss
  let W' := fun t=>P.W (ρ t)
  let Z' := fun t=>Z (ρ t)
  let s' := fun t=>s (ρ t)
  let pc := (P.cov j).pk.rebase ρ rs
  let qc := pc.asPrepared (fun t=>sp (ρ t))
  let α := fun t=>L.θ (σ t)
  let β := pc.α
  let U := fun t=>coordinates (fun i=>Z' t (A i)) (α t)
  let V := fun t=>coordinates (fun i=>Z' t (B.A j i)) (β t)
  let Pr := fun t=>orthogonalResidual (fun i=>W' t (X.block.p i)) (X.block.hp t) (U t)
  let Qr := fun t=>orthogonalResidual (fun i=>W' t (qc.p i)) (qc.hp t) (V t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>Pr t) 0
  let u := fun t=>compactSiteWeight (fun _ : Fin 1=>Qr t) 0
  let q := (P.cov j).pk.val
  let e := fun k=>v (B.D (l k))
  have xe k : dot (e k) X.val≤0 := X.polar _ (B.dm (l k)) (ldis k) (B.dz (l k))
  have xq : dot X.val q≤0 :=
    normalized_relative_pair_score_nonpositive _ Pr Qr w u K X.weight 0 X.val q
      (two_prepared_blocks_relative_score W' Z' P.o (fun D=>D∈base) s' (fun t=>sp (ρ t)) K P.S A (B.A j)
        (B.am j) jdis α β (fun t i=>le_of_lt (pc.ap t i)) pc.am X.block qc)
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      X.limW (jz ▸ pc.weightL) (by rw [AwgnFieldToolkit.mul_zero]) X.limV pc.valL
  have ge k : dot (e k) X.val=0 :=
    polar_guard_blocks_every_positive_coordinate e r X.val q (fun k=>le_of_lt (rp k)) rel xe xq k (rp k)
  have tail b : dot (v (B.A j b)) X.val=0 :=
    positive_dependency_polar_is_orthogonal (fun i=>v (B.A j i)) (B.l j) (B.lp j) (B.lz j) X.val
      (fun i=>X.polar _ (B.am j i) (jdis i) (B.az j i)) b
  intro b
  exact Fin.addCases (motive:=fun b=>dot (B.activatesSomeProbes j l b) X.val=0)
    (fun a=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_left] using tail a.succ)
    (fun k=>by simpa only [FourteenthLowFamilyLabelsSevenResidual.activatesSomeProbes,joinVectors,Fin.addCases_right] using ge k) b


set_option maxHeartbeats 37000000 in
theorem LowSomeGuardsInitialActivationSevenResidual.retained_absorbs_last_disjoint_six {m n f h zc : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin zc→Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowSomeGuardsInitialActivationSevenResidual B i j d P y) (l : Fin B.b) (ij : i≠j)
    (dl : ∀ k,d k≠l) (cross : ∀ k,dot (v (B.D (d k))) (v (B.D l))=0)
    (rank : B.k i+B.k j+zc=4) (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : Fin zc→R) (rp : ∀ k,0<r k) (relA : (P.cov i).pk.val=(fun u=> -(coordinates (fun k=>v (B.D (d k))) r u)))
    (c : R) (cp : 0<c) (relB : ∀ u,(P.cov j).pk.val u+c*v (B.D l) u=0)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (TwoMacroSubtargetWitness base Z B.F f) ∨ OneMacroTerminalSevenResidual base Z B.F f := by
  classical
  let P' := P.rebase H.stage.σ H.stage.ss
  have jl : (P'.cov j).pk.weight=0 := jz
  have relB' u : (P'.cov j).pk.val u+c*v (B.D l) u=0 := relB u
  obtain ⟨J⟩ := B.low_one_guard_initial_activation j i (Ne.symm ij) l P' jl c cp relB' K0
    (fun t=>sp (H.stage.σ t)) y (fun i j=>limit_along_strict_steps _ _ (yl i j) H.stage.σ H.stage.ss)
  let L := H.stage.alongSixResidual J.stage.σ J.stage.ss
  let R' := J.stage.unbaseSixResidual (fr:=P.frame) H.stage.σ H.stage.ss
  obtain ⟨σ,ss,⟨X⟩,⟨Y⟩⟩ := two_histories_compact_on_common_tail L R' P.WL H.mem H.inj J.mem J.inj sp ω v P.iw P.iv
  let A := B.activatesSomeSites i d
  let C := B.activatesOneSites j l
  let E := B.activatesSomeProbes i d
  let F := B.activatesOneProbes j l
  let EF := joinVectors E F
  let x := X.val
  let q := Y.val
  have dis a b : C a≠A b := Fin.addCases (motive:=fun a=>C a≠A b)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using H.jdis a b)
    (fun _=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using H.ddis l dl b) a
  have gl a : B.D l≠A a := H.ddis l dl a
  have gd k a : B.D (d k)≠C a := Fin.addCases (motive:=fun a=>B.D (d k)≠C a)
    (fun a=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.da (d k) j a)
    (fun _=>by simpa only [C,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using
      (show B.D (d k)≠B.D l from fun eq=>dl k (B.di eq))) a
  have probeOr a b : dot (E a) (F b)=0 := by
    refine Fin.addCases (motive:=fun b=>dot (E a) (F b)=0) ?_ ?_ b
    · intro b
      simpa only [F,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using H.pTail a b.succ
    · intro _
      simpa only [F,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using H.pD l dl a cross
  have xd a : dot (F a) x=0 := historical_compact_orthogonal_opposed_guardSevenResidual B P A E L σ ss X j l H.jdis gl jz c cp relB sp a
  have yd a : dot (E a) q=0 := historical_compact_orthogonal_opposed_guard_family_seven B P C F R' σ ss Y i d J.jdis gd iz r rp relA sp a
  have efI : CoordinateIndependent EF := AwgnFieldProjection.independent_orthogonal_join _ _ H.pInd J.pInd probeOr
  have efW u a : dot (P.W0 u) (EF a)=0 :=
    Fin.addCases (motive:=fun a=>dot (P.W0 u) (EF a)=0)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using H.pW u a)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right,F,P',FourteenthVariableSimplexFrameSevenResidual.rebase] using J.pW u a) a
  have efy a b : dot (EF a) (y b)=0 :=
    Fin.addCases (motive:=fun a=>dot (EF a) (y b)=0)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using H.pY a b)
      (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using J.pY a b) a
  have efx a : dot (EF a) x=0 := Fin.addCases (motive:=fun a=>dot (EF a) x=0)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using X.orthE a)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using xd a) a
  have efq a : dot (EF a) q=0 := Fin.addCases (motive:=fun a=>dot (EF a) q=0)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_left] using yd a)
    (fun a=>by simpa only [EF,joinVectors,Fin.addCases_right] using Y.orthE a) a
  have dim : (B.k i+zc)+(B.k j+1)=5 := by omega
  have time t : R'.σ t=L.σ t := rfl
  let PB : HistoricalCompactOn (R'.withExactScheduleSix L.σ time) P.W0 ω v σ := Y
  exact aligned_two_history_arbitrary_arity_no_spare_terminal_seven L R' time σ ss X PB (by omega) (by omega) H.mem J.mem H.inj J.inj
    dis B.F B.fm B.fi H.fdis J.fdis y yl dim efI efW efx efq efy P.WL sp P.iw P.iv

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
