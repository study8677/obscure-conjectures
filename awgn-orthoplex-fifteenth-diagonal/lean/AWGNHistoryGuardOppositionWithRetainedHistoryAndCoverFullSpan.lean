import AWGNAlignedTwoHistoryCoverFullSpanSeven
import AWGNFourteenthOneGuardHistoryGuardOpposed
import AWGNHistoryRetainedOpposedCalibratedStageExactSeven
import AWGNAlignedTwoHistoryArbitraryArityFullSpanSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 26000000 in
theorem history_guard_opposition_with_retained_history_and_cover_full_span {m n f a b e h c u : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin (a+1)→CentroidBlock m} {B : Fin (b+1)→CentroidBlock m} {E : Fin e→Fin (n+7)→R}
    {D : Fin h→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B D)
    (time : ∀ t,R0.σ t=L.σ t)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L W0 ω v σ)
    (Y : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (C : CentroidBlock m) (cg : C∈base) (cz : ω C=0)
    (ca : ∀ i,C≠A i) (cb : ∀ i,C≠B i)
    (ag : ∀ i,A i∈base) (ai : Function.Injective A)
    (bg : ∀ i,B i∈base) (_bi : Function.Injective B)
    (ba : ∀ i j,B i≠A j)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,F i∈base) (fi : Function.Injective F)
    (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j) (fc : ∀ i,F i≠C)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (r : R) (rp : 0<r) (xz : X.weight=0)
    (opp : X.val=(fun j=> -(r*v C j)))
    (dim : ((e+1)+h)+u=7)
    (EI : CoordinateIndependent E) (EW : ∀ i j,dot (W0 i) (E j)=0) (Ey : ∀ i j,dot (E i) (y j)=0)
    (EC : ∀ i,dot (E i) (v C)=0)
    (Cy : ∀ i,dot (v C) (y i)=0)
    (Cpos : 0<dot (v C) (v C))
    (ED : ∀ i j,dot (E i) (D j)=0)
    (CD : ∀ j,dot (v C) (D j)=0)
    (DI : CoordinateIndependent D) (DW : ∀ i j,dot (W0 i) (D j)=0) (Dy : ∀ i j,dot (D i) (y j)=0)
    (EY : ∀ i,dot (E i) Y.val=0) (CY : dot (v C) Y.val=0)
    (cross : ∀ L' : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr
      (appendReservedOwner A C) (joinVectors E (fun _ : Fin 1=>v C)),
      ∀ (δ : Nat→Nat),StrictSteps δ → ∀ X' : HistoricalCompactOn L' W0 ω v δ,
        ∀ a,dot (D a) X'.val=0)
    (U : Fin (c+1)→CentroidBlock m) (ug : ∀ a,U a∈base)
    (ua : ∀ i j,U i≠A j) (ub : ∀ i j,U i≠B j) (uc : ∀ i,U i≠C) (fu : ∀ i j,F i≠U j)
    (PU : SimplexCompactCovering W W0 Z o (fun D=>D∈base) U s K S v id)
    (T : Fin u→Fin (n+7)→R) (pick : Fin u→Fin (c+1)) (pickEq : ∀ b,T b=v (U (pick b)))
    (uz : ∀ a,ω (U a)=0) (ul : Fin (c+1)→R) (ulp : ∀ a,0<ul a)
    (ulz : coordinates (fun a=>v (U a)) ul=(fun _=>0))
    (ti : CoordinateIndependent T) (tw : ∀ a b,dot (W0 a) (T b)=0)
    (ty : ∀ a b,dot (T a) (y b)=0) (tp : ∀ a,dot (T a) PU.val=0)
    (ET : ∀ a b,dot (E a) (T b)=0) (DT : ∀ a b,dot (D a) (T b)=0) (CT : ∀ a,dot (v C) (T a)=0)
    (eP : ∀ a,dot (E a) PU.val=0) (dP : ∀ a,dot (D a) PU.val=0) (cP : dot (v C) PU.val=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z F (3+f)) := by
  let old := fun t=>L.σ (σ t)
  have os := strict_steps_compose_sequences L.σ σ L.ss ss
  obtain ⟨_J,Act,_shift⟩ := X.activateRemainingGuardOnSampledBaseSeven ss WL K0 sp ag ai
    EI EW C cg ca cz Cpos EC r rp xz opp iw iv
  let L' := Act.unbaseSixResidual (fr:=fr) old os
  let τ := Act.σ
  have ts := Act.ss
  have te t : L'.σ t=L.σ (σ (τ t)) := rfl
  let χ := fun t=>σ (τ t)
  have cs := strict_steps_compose_sequences σ τ ss ts
  let R' := R0.withExactScheduleSix L.σ time
  let Ra := R'.alongSixResidual χ cs
  have time' t : Ra.σ t=L'.σ t := (te t).symm
  let Ra' := Ra.withExactScheduleSix L'.σ time'
  let M := appendReservedOwner A C
  have mg b : M b∈base := Fin.addCases (motive:=fun b=>M b∈base)
    (fun b=>by simpa only [M,append_reserved_owner_left] using ag b)
    (fun _=>by simpa only [M,append_reserved_owner_right] using cg) b
  have mi := append_reserved_owner_injective A C ai (fun i=>Ne.symm (ca i))
  obtain ⟨δ,ds,⟨X'⟩⟩ := L'.compactOn_some WL mg mi sp ω v iw iv
  have es := strict_steps_compose_sequences τ δ ts ds
  let Y0 := Y.along (fun t=>τ (δ t)) es
  let J := joinVectors E (fun _ : Fin 1=>v C)
  have clocks : (fun t=>L.σ (σ (τ (δ t))))=(fun t=>L'.σ (δ t)) :=
    funext (fun t=>(te (δ t)).symm)
  -- Transport the exact sample of the retained history onto the new schedule.
  let β := fun t=>Ra'.θ (δ t)
  let packet (seq : Nat→Nat) :=
    ∃ block : PreparedBlockCrossBudget (fun t=>W (seq t)) (fun t=>Z (seq t)) o (fun D=>D∈base)
      (fun t=>s (seq t)) K S B β,
    let U := fun t=>coordinates (fun a=>Z (seq t) (B a)) (β t)
    let res := fun t=>orthogonalResidual (fun i=>W (seq t) (block.p i)) (block.hp t) (U t)
    let w := fun t=>compactSiteWeight (fun _ : Fin 1=>res t) 0
    RealConverges w Y.weight ∧
    (∀ i,RealConverges (fun t=>w t*res t i) (Y.val i)) ∧
    (∀ i,RealConverges (fun t=>w t*orthogonalResidual (W (seq t)) (fr.2.2.2.2.2.2.2.1 (seq t)) (U t) i) (Y.val i))
  have packet0 : packet (fun t=>L.σ (σ (τ (δ t)))) := ⟨Y0.block,Y0.limW,Y0.limV,Y0.global⟩
  obtain ⟨block,lw,lv,gl⟩ : packet (fun t=>L'.σ (δ t)) := clocks ▸ packet0
  let Y' : HistoricalCompactOn Ra' W0 ω v δ := ⟨Y.weight,Y.val,block,lw,lv,gl,Y.mass,Y.orthW,Y.orthE,Y.polar⟩
  have ci := one_row_independent_of_positive (v C) Cpos
  have ji := AwgnFieldProjection.independent_orthogonal_join E (fun _ : Fin 1=>v C) EI ci (fun a _=>EC a)
  have geo := physical_mixed_frame_limit_geometry W W0 WL Z o (fun D=>D∈base) s K H Q S G fr
  have CW a : dot (W0 a) (v C)=0 := geo.2.1 _ cg _ _
    (fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (iv _ cg) a
  have jw a b : dot (W0 a) (J b)=0 := Fin.addCases (motive:=fun b=>dot (W0 a) (J b)=0)
    (fun b=>by simpa only [J,joinVectors,Fin.addCases_left] using EW a b)
    (fun _=>by simpa only [J,joinVectors,Fin.addCases_right] using CW a) b
  have lift x (e : ∀ a,dot (E a) x=0) (c : dot (v C) x=0) a : dot (J a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (J a) x=0)
      (fun a=>by simpa only [J,joinVectors,Fin.addCases_left] using e a)
      (fun _=>by simpa only [J,joinVectors,Fin.addCases_right] using c) a
  let N := joinVectors J D
  have JD a b : dot (J a) (D b)=0 := lift _ (ED · b) (CD b) a
  have ni := AwgnFieldProjection.independent_orthogonal_join J D ji DI JD
  have nw a b : dot (W0 a) (N b)=0 := Fin.addCases (motive:=fun b=>dot (W0 a) (N b)=0)
    (fun b=>by simp only [N,joinVectors,Fin.addCases_left]; exact jw a b)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_right] using DW a b) b
  have mix2 x (j : ∀ a,dot (J a) x=0) (d : ∀ a,dot (D a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (N a) x=0)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using j a)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_right] using d a) a
  have sep z (za : ∀ a,z≠A a) (zc : z≠C) a : z≠M a :=
    Fin.addCases (motive:=fun a=>z≠M a)
      (fun a=>by simpa only [M,append_reserved_owner_left] using za a)
      (fun _=>by simpa only [M,append_reserved_owner_right] using zc) a
  let Q := joinVectors N T
  have qi : CoordinateIndependent Q :=
    AwgnFieldProjection.independent_orthogonal_join _ _ ni ti (fun a b=>mix2 _ (lift _ (ET · b) (CT b)) (DT · b) a)
  have qw a b : dot (W0 a) (Q b)=0 := Fin.addCases (motive:=fun b=>dot (W0 a) (Q b)=0)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_left] using nw a b)
    (fun b=>by simpa only [Q,joinVectors,Fin.addCases_right] using tw a b) b
  have qu x (ex : ∀ a,dot (N a) x=0) (tx : ∀ a,dot (T a) x=0) a : dot (Q a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (Q a) x=0)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_left] using ex a)
      (fun a=>by simpa only [Q,joinVectors,Fin.addCases_right] using tx a) a
  have uc' i := sep _ (ua i) (uc i)
  have xt b : dot (T b) X'.val=0 := by rw [pickEq];exact X'.orthogonalPositiveCore U ug uz uc' ul ulp ulz (pick b)
  have yt b : dot (T b) Y'.val=0 := by rw [pickEq];exact Y'.orthogonalPositiveCore U ug uz ub ul ulp ulz (pick b)
  exact aligned_two_history_cover_full_span_terminal_seven L' Ra time' δ ds X' Y'
    mg bg (fun i=>sep _ (ba i) (Ne.symm (cb i))) U ug uc' ub PU F fg fi (fun i=>sep _ (fa i) (fc i)) fb fu y yl
    T dim qi qw (qu _ (mix2 _ X'.orthE (cross L' δ ds X')) xt) (qu _ (mix2 _ (lift _ EY CY) Y'.orthE) yt)
    (qu _ (mix2 _ (lift _ eP cP) dP) tp) (fun a b=>qu _ (mix2 _ (lift _ (Ey · b) (Cy b)) (Dy · b)) (ty · b) a) WL sp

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
