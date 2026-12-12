import AWGNZeroMergedBlocksTargetEdges
import AWGNPhysicalWeightedDeficitFullRowBudget
import AWGNFourInteriorUnionFrame

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

structure PreparedBlockCrossBudget {m n d a : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R)
    (K S : R) (A : Fin a→CentroidBlock m) (γ : Nat→Fin a→R) where
  r : Nat
  p : Fin r→Fin n
  loc : Fin r→Fin a
  po : ∀ i,o (p i)=A (loc i)
  hp : ∀ t,CoordinateIndependent (fun i=>W t (p i))
  loss : Nat→R
  axis : Nat→R
  coeff : Nat→R
  loss0 : ∀ t,0≤loss t
  axis0 : ∀ t,0≤axis t
  coeff0 : ∀ t,0≤coeff t
  lossL : RealConverges loss 0
  axisL : RealConverges (fun t=>axis t/s t) S
  coeffL : RealConverges coeff 0
  ext : ∀ t D,good D→(∀ j,D≠A j)→
    let U := coordinates (fun i=>Z t (A i)) (γ t)
    let P := orthogonalResidual (fun i=>W t (p i)) (hp t) U
    dot U (Z t D)≤K ∧ realAbs (dot U (Z t D)-dot P (Z t D))≤loss t*(K-dot U (Z t D))
  ax : ∀ t i,(∀ j,o i≠A j)→
    let U := coordinates (fun i=>Z t (A i)) (γ t)
    let P := orthogonalResidual (fun i=>W t (p i)) (hp t) U
    realAbs (dot (W t i) P)≤axis t*(K-dot U (Z t (o i)))
  budget : ∀ t i,s t*realAbs (projectionCoefficients (fun i=>W t (p i)) (hp t)
    (coordinates (fun i=>Z t (A i)) (γ t)) i)≤coeff t*γ t (loc i)

set_option maxHeartbeats 6500000 in
theorem two_prepared_blocks_relative_score {m n d a b : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (sp : ∀ t,0<s t) (K S : R)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m)
    (bg : ∀ i,good (B i)) (ba : ∀ i j,B i≠A j)
    (α : Nat→Fin a→R) (β : Nat→Fin b→R)
    (β0 : ∀ t i,0≤β t i) (βm : ∀ t,finSum (β t)=1)
    (L : PreparedBlockCrossBudget W Z o good s K S A α)
    (Rr : PreparedBlockCrossBudget W Z o good s K S B β) :
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let V := fun t=>coordinates (fun i=>Z t (B i)) (β t)
    let P := fun t=>orthogonalResidual (fun i=>W t (L.p i)) (L.hp t) (U t)
    let Q := fun t=>orthogonalResidual (fun i=>W t (Rr.p i)) (Rr.hp t) (V t)
    RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K := by
  intro U V P Q
  have be t : s t*(L.axis t/s t)=L.axis t := by
    have h := AwgnFieldToolkit.div_mul_cancel (a:=L.axis t) (show s t≠0 by have X:=sp t;grind only)
    grind only
  let Y := fun t i=>Z t (B i)
  let T := fun t i=>W t (Rr.p i)
  let coeff := fun t=>projectionCoefficients (T t) (Rr.hp t) (V t)
  apply scaled_two_owner_external_cross_tail U P Y β β0 βm T coeff Rr.loc K S
    L.loss s (fun t=>L.axis t/s t) Rr.coeff L.loss0 sp
    (fun t=>frame_div_nonnegative _ _ (L.axis0 t) (sp t)) Rr.coeff0 L.lossL L.axisL Rr.coeffL
    (fun t i=>(L.ext t _ (bg i) (ba i)).1) (fun t i=>(L.ext t _ (bg i) (ba i)).2) ?_ Rr.budget
  intro t i
  rw [be,dot_comm (P t)]
  have H := L.ax t (Rr.p i) (fun j=>by rw [Rr.po];exact ba _ _)
  rwa [Rr.po] at H

set_option maxHeartbeats 8000000 in
theorem prepare_block_cross_budget {m n d a : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (γ : Nat→Fin a→R) (gp : ∀ t i,0<γ t i) (gm : ∀ t,finSum (γ t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*γ t j/γ t i) 0) :
    ∃ J : Nat,Nonempty (PreparedBlockCrossBudget (fun t=>W (t+J)) (fun t=>Z (t+J)) o good
        (fun t=>s (t+J)) K S A (fun t=>γ (t+J))) := by
  obtain ⟨r,p,loc,po,pi,co,_,hp⟩ :=
    selected_union_owner_frame W fr.2.2.2.2.2.2.2.1 o A (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  obtain ⟨e,b,M,M0,ML,e0,b0,eL,bL,_,J,tails⟩ :=
    physical_weighted_deficit_projection_with_axis_and_coefficient_rate W Z o A good ag (fun _ _ h=>ai h)
      s K H Q S G sp fr p loc pi po hp γ gp gm rate
  let Sh := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>convergence_after_common_tail u c h J
  exact ⟨J,⟨⟨r,p,loc,po,(fun t=>hp (t+J)),(fun t=>e (t+J)),(fun t=>b (t+J)),(fun t=>M (t+J)),
    (fun t=>e0 _),(fun t=>b0 _),(fun t=>M0 _),Sh _ _ eL,Sh _ _ bL,Sh _ _ ML,
    (fun t D hd dd=>(tails _ (by omega)).1 D hd dd),
    (fun t i hi=>(tails _ (by omega)).2.1 i hi),(fun t i=>(tails _ (by omega)).2.2 i)⟩⟩⟩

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
