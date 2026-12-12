import AWGNHistoricalCompactSelectedGuardsActivationSeven
import AWGNAlignedTwoHistoryArbitraryArityFullSpanSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 23000000 in
theorem aligned_calibrated_stage_zero_retained_full_span {m n f b h a e : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {B : Fin b→CentroidBlock m} {T : Fin h→Fin (n+7)→R}
    {A' : Fin a→CentroidBlock m} {E' : Fin e→Fin (n+7)→R}
    (L' : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A' E')
    (R' : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B T)
    (σ τ : Nat→Nat) (ss : StrictSteps σ) (ts : StrictSteps τ)
    (time' : ∀ t,L'.σ t=R'.σ (σ (τ t)))
    (Y : HistoricalCompactOn R' W0 ω v σ) (yz : Y.val=(fun _=>0))
    (ap : 0<a) (bp : 0<b) (mg : ∀ a,A' a∈base) (mi : Function.Injective A')
    (bg : ∀ a,B a∈base) (bi : Function.Injective B) (ab : ∀ a b,A' a≠B b)
    (F : Fin f→CentroidBlock m) (fg : ∀ a,F a∈base) (fi : Function.Injective F)
    (fa : ∀ a b,F a≠A' b) (fb : ∀ a b,F a≠B b)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ a b,RealConverges (fun t=>Z t (F a) b) (y a b))
    (sp : ∀ t,0<s t) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (dim : e+h=7)
    (EI : CoordinateIndependent E') (EW : ∀ i j,dot (W0 i) (E' j)=0) (Ey : ∀ i j,dot (E' i) (y j)=0)
    (TI : CoordinateIndependent T) (TW : ∀ i j,dot (W0 i) (T j)=0) (Ty : ∀ i j,dot (T i) (y j)=0)
    (ET : ∀ i j,dot (E' i) (T j)=0)
    (cross : ∀ (δ : Nat→Nat),StrictSteps δ → ∀ X' : HistoricalCompactOn L' W0 ω v δ,∀ a,dot (T a) X'.val=0) :
    Nonempty (TwoMacroSubtargetWitness base Z F (f+2)) := by
  let ξ := fun t=>σ (τ t)
  have xs := strict_steps_compose_sequences σ τ ss ts
  let Ra := R'.alongSixResidual ξ xs
  have tm t : Ra.σ t=L'.σ t := (time' t).symm
  let Ra' := Ra.withExactScheduleSix L'.σ tm
  obtain ⟨δ,ds,⟨X'⟩⟩ := L'.compactOn_some WL mg mi sp ω v iw iv
  let η := fun t=>τ (δ t)
  have es := strict_steps_compose_sequences τ δ ts ds
  let Y0 := Y.along η es
  have clocks : (fun t=>R'.σ (σ (η t)))=(fun t=>L'.σ (δ t)) :=
    funext (fun t=>(time' (δ t)).symm)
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
  have packet0 : packet (fun t=>R'.σ (σ (η t))) := ⟨Y0.block,Y0.limW,Y0.limV,Y0.global⟩
  obtain ⟨block,lw,lv,gl⟩ : packet (fun t=>L'.σ (δ t)) := clocks ▸ packet0
  let Y' : HistoricalCompactOn Ra' W0 ω v δ := ⟨Y.weight,Y.val,block,lw,lv,gl,Y.mass,Y.orthW,Y.orthE,Y.polar⟩
  let N := joinVectors E' T
  have ni := AwgnFieldProjection.independent_orthogonal_join _ _ EI TI ET
  have nw a b : dot (W0 a) (N b)=0 := Fin.addCases (motive:=fun b=>dot (W0 a) (N b)=0)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_left] using EW a b)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_right] using TW a b) b
  have mix x (e : ∀ a,dot (E' a) x=0) (t : ∀ a,dot (T a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (N a) x=0)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using e a)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_right] using t a) a
  have zY : Y'.val=(fun _=>0) := yz
  exact aligned_two_history_arbitrary_arity_full_span_terminal_seven L' Ra tm δ ds X' Y'
    ap bp mg bg mi bi (fun b a=>Ne.symm (ab a b))
    F fg fi fa fb y yl dim ni nw
    (mix _ X'.orthE (cross δ ds X')) (fun a=>by rw [zY];exact AwgnFieldProjection.dot_zero_right _)
    (fun a b=>mix _ (Ey · b) (Ty · b) a) WL sp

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
