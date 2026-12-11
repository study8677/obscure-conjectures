import AWGNHistoricalCompactSelectedGuardsActivationSeven
import AWGNAlignedTwoHistoryArbitraryArityFullSpanSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 23000000 in
theorem history_absorbs_guard_family_zero_retained_full_span {m n f a b e h r : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {W : Nat→Fin n→Fin (n+7)→R} {W0 : Fin n→Fin (n+7)→R}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {o : Fin n→CentroidBlock m}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o (fun D=>D∈base) s K H Q S G}
    {A : Fin (a+1)→CentroidBlock m} {B : Fin (b+1)→CentroidBlock m}
    {E : Fin e→Fin (n+7)→R} {T : Fin h→Fin (n+7)→R}
    (L : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr A E)
    (R0 : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr B T)
    (time : ∀ t,R0.σ t=L.σ t)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (X : HistoricalCompactOn L W0 ω v σ)
    (Y : HistoricalCompactOn (R0.withExactScheduleSix L.σ time) W0 ω v σ)
    (yz : Y.val=(fun _=>0))
    (D : Fin r→CentroidBlock m) (dg : ∀ a,D a∈base) (dz : ∀ a,ω (D a)=0)
    (da : ∀ d a,D d≠A a) (db : ∀ d a,D d≠B a)
    (di : Function.Injective D) (dI : CoordinateIndependent (fun d=>v (D d)))
    (ag : ∀ a,A a∈base) (ai : Function.Injective A) (bg : ∀ a,B a∈base) (bi : Function.Injective B)
    (ab : ∀ a b,A a≠B b)
    (F : Fin f→CentroidBlock m) (fg : ∀ a,F a∈base) (fi : Function.Injective F)
    (fa : ∀ a b,F a≠A b) (fb : ∀ a b,F a≠B b) (fd : ∀ a d,F a≠D d)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ a b,RealConverges (fun t=>Z t (F a) b) (y a b))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (iw : ∀ D∈base,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D∈base,∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j))
    (u : Fin r→R) (up : ∀ a,0<u a) (xz : X.weight=0)
    (opp : X.val=(fun j=> -(coordinates (fun a=>v (D a)) u j)))
    (dim : (e+r)+h=7)
    (EI : CoordinateIndependent E) (EW : ∀ i j,dot (W0 i) (E j)=0) (Ey : ∀ i j,dot (E i) (y j)=0)
    (TI : CoordinateIndependent T) (TW : ∀ i j,dot (W0 i) (T j)=0) (Ty : ∀ i j,dot (T i) (y j)=0)
    (ED : ∀ i j,dot (E i) (v (D j))=0)
    (ET : ∀ i j,dot (E i) (T j)=0) (DT : ∀ i j,dot (v (D i)) (T j)=0)
    (Dy : ∀ i j,dot (v (D i)) (y j)=0)
    (cross : ∀ L' : ActivatedSimplexGuards W Z o (fun D=>D∈base) s K H Q S G fr
      (Fin.addCases A D) (joinVectors E (fun d=>v (D d))),
      ∀ (δ : Nat→Nat),StrictSteps δ → ∀ X' : HistoricalCompactOn L' W0 ω v δ,
        ∀ a,dot (T a) X'.val=0) :
    Nonempty (TwoMacroSubtargetWitness base Z F (f+2)) := by
  obtain ⟨J,L',time'⟩ := X.activateSelectedGuardsSeven ss WL K0 sp ag ai EI EW
    D dg da dz dI di ED u up xz opp iw iv
  let θ := fun t=>t+J
  have ts : StrictSteps θ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let ξ := fun t=>σ (θ t)
  have xs := strict_steps_compose_sequences σ θ ss ts
  let R' := R0.withExactScheduleSix L.σ time
  let Ra := R'.alongSixResidual ξ xs
  have tm t : Ra.σ t=L'.σ t := (time' t).symm
  let Ra' := Ra.withExactScheduleSix L'.σ tm
  let M : Fin ((a+1)+r)→CentroidBlock m := Fin.addCases A D
  have mg a : M a∈base := Fin.addCases (motive:=fun a=>M a∈base)
    (fun a=>by simpa only [M,Fin.addCases_left] using ag a)
    (fun a=>by simpa only [M,Fin.addCases_right] using dg a) a
  have mi : Function.Injective M := fin_join_injective_disjoint A D ai di (fun a d=>Ne.symm (da d a))
  obtain ⟨δ,ds,⟨X'⟩⟩ := L'.compactOn_some WL mg mi sp ω v iw iv
  let η := fun t=>θ (δ t)
  have es := strict_steps_compose_sequences θ δ ts ds
  let Y0 := Y.along η es
  have clocks : (fun t=>L.σ (σ (η t)))=(fun t=>L'.σ (δ t)) :=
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
  have packet0 : packet (fun t=>L.σ (σ (η t))) := ⟨Y0.block,Y0.limW,Y0.limV,Y0.global⟩
  obtain ⟨block,lw,lv,gl⟩ : packet (fun t=>L'.σ (δ t)) := clocks ▸ packet0
  let Y' : HistoricalCompactOn Ra' W0 ω v δ := ⟨Y.weight,Y.val,block,lw,lv,gl,Y.mass,Y.orthW,Y.orthE,Y.polar⟩
  let E' := joinVectors E (fun d=>v (D d))
  let N := joinVectors E' T
  have EI' := AwgnFieldProjection.independent_orthogonal_join _ _ EI dI ED
  have et a b : dot (E' a) (T b)=0 := Fin.addCases (motive:=fun a=>dot (E' a) (T b)=0)
    (fun a=>by simpa only [E',joinVectors,Fin.addCases_left] using ET a b)
    (fun a=>by simpa only [E',joinVectors,Fin.addCases_right] using DT a b) a
  have ni := AwgnFieldProjection.independent_orthogonal_join _ _ EI' TI et
  have geo := physical_mixed_frame_limit_geometry W W0 WL Z o (fun D=>D∈base) s K H Q S G fr
  have dw a b : dot (W0 a) (v (D b))=0 := geo.2.1 _ (dg b) _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (iv _ (dg b)) a
  have ew a b : dot (W0 a) (E' b)=0 := Fin.addCases (motive:=fun b=>dot (W0 a) (E' b)=0)
    (fun b=>by simpa only [E',joinVectors,Fin.addCases_left] using EW a b)
    (fun b=>by simpa only [E',joinVectors,Fin.addCases_right] using dw a b) b
  have nw a b : dot (W0 a) (N b)=0 := Fin.addCases (motive:=fun b=>dot (W0 a) (N b)=0)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_left] using ew a b)
    (fun b=>by simpa only [N,joinVectors,Fin.addCases_right] using TW a b) b
  have mix x (e : ∀ a,dot (E' a) x=0) (t : ∀ a,dot (T a) x=0) a : dot (N a) x=0 :=
    Fin.addCases (motive:=fun a=>dot (N a) x=0)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_left] using e a)
      (fun a=>by simpa only [N,joinVectors,Fin.addCases_right] using t a) a
  have ey a b : dot (E' a) (y b)=0 := Fin.addCases (motive:=fun a=>dot (E' a) (y b)=0)
    (fun a=>by simpa only [E',joinVectors,Fin.addCases_left] using Ey a b)
    (fun a=>by simpa only [E',joinVectors,Fin.addCases_right] using Dy a b) a
  have sep U (ua : ∀ a,U≠A a) (ud : ∀ d,U≠D d) a : U≠M a :=
    Fin.addCases (motive:=fun a=>U≠M a)
      (fun a=>by simpa only [M,Fin.addCases_left] using ua a)
      (fun d=>by simpa only [M,Fin.addCases_right] using ud d) a
  have zY : Y'.val=(fun _=>0) := yz
  exact aligned_two_history_arbitrary_arity_full_span_terminal_seven L' Ra tm δ ds X' Y'
    (by omega) (by omega) mg bg mi bi
    (fun b a=>sep _ (fun a=>Ne.symm (ab a b)) (fun d=>Ne.symm (db d b)) a)
    F fg fi (fun a=>sep _ (fa a) (fd a)) fb y yl dim ni nw
    (mix _ X'.orthE (cross L' δ ds X')) (fun a=>by rw [zY];exact AwgnFieldProjection.dot_zero_right _)
    (fun a b=>mix _ (ey · b) (Ty · b) a) WL sp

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
