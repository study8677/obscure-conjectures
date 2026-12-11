import AWGNPositiveDependencyOpposedGuardMerge
import AWGNScaledTwoOwnerCrossTail

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

structure ZeroMergedBlockCrossPacket {m n d a : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R)
    (K S : R) (A : Fin a→CentroidBlock m) (γ : Nat→Fin a→R) where
  r : Nat
  p : Fin r→Fin n
  loc : Fin r→Fin a
  po : ∀ i,o (p i)=A (loc i)
  hp : ∀ t,CoordinateIndependent (fun i=>W t (p i))
  simpZero : ∀ j,RealConverges (fun t=>orthogonalResidual (fun i=>W t (p i)) (hp t)
    (coordinates (fun i=>Z t (A i)) (γ t)) j) 0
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

def ZeroMergedBlockCrossPacket.along {m n d a : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K S : R} {A : Fin a→CentroidBlock m} {γ : Nat→Fin a→R}
    (P : ZeroMergedBlockCrossPacket W Z o good s K S A γ) (σ : Nat→Nat) (ss : StrictSteps σ) :
    ZeroMergedBlockCrossPacket (fun t=>W (σ t)) (fun t=>Z (σ t)) o good (fun t=>s (σ t)) K S A (fun t=>γ (σ t)) := by
  let L := fun (u : Nat→R) (a : R) (H : RealConverges u a)=>limit_along_strict_steps u a H σ ss
  exact ⟨P.r,P.p,P.loc,P.po,(fun t=>P.hp (σ t)),(fun j=>L _ _ (P.simpZero j)),
    (fun t=>P.loss (σ t)),(fun t=>P.axis (σ t)),(fun t=>P.coeff (σ t)),
    (fun t=>P.loss0 _),(fun t=>P.axis0 _),(fun t=>P.coeff0 _),
    L _ _ P.lossL,L _ _ P.axisL,L _ _ P.coeffL,
    (fun t=>P.ext (σ t)),(fun t=>P.ax (σ t)),(fun t=>P.budget (σ t))⟩

set_option maxHeartbeats 6500000 in
theorem two_zero_merged_blocks_target_dot_edges {m n d a b f : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (sp : ∀ t,0<s t) (K S : R)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m)
    (F : Fin f→CentroidBlock m) (fg : ∀ i,good (F i)) (bg : ∀ i,good (B i))
    (ba : ∀ i j,B i≠A j) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (F0 : ∀ i j,RealConverges (fun t=>Z t (F i) j) 0)
    (α : Nat→Fin a→R) (β : Nat→Fin b→R)
    (β0 : ∀ t i,0≤β t i) (βm : ∀ t,finSum (β t)=1)
    (L : ZeroMergedBlockCrossPacket W Z o good s K S A α)
    (Rr : ZeroMergedBlockCrossPacket W Z o good s K S B β) :
    let X := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let Y := fun t=>coordinates (fun i=>Z t (B i)) (β t)
    HasTargetDotEdges (f+2) (fun t=>Fin.cases (X t) (Fin.cases (Y t) (fun i=>Z t (F i)))) := by
  intro U V
  let P := fun t=>orthogonalResidual (fun i=>W t (L.p i)) (L.hp t) (U t)
  let Q := fun t=>orthogonalResidual (fun i=>W t (Rr.p i)) (Rr.hp t) (V t)
  have dot0 {X Y : Nat→Fin d→R} (x : ∀ j,RealConverges (fun t=>X t j) 0) (y : ∀ j,RealConverges (fun t=>Y t j) 0) :
      RealConverges (fun t=>dot (X t) (Y t)) 0 := by
    have h := limit_dot _ _ _ _ x y
    simpa only [AwgnFieldProjection.dot_zero_right] using h
  have be t : s t*(L.axis t/s t)=L.axis t := by
    have h := AwgnFieldToolkit.div_mul_cancel (a:=L.axis t) (show s t≠0 by have X:=sp t;grind only)
    grind only
  have UV : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K := by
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
  have uv := relative_score_tail_limit UV (dot0 L.simpZero Rr.simpZero)
  have uf i : RealConverges (fun t=>dot (U t) (Z t (F i))) 0 := by
    have Rl : RelativeScoreTail (fun t=>dot (U t) (Z t (F i))) (fun t=>dot (P t) (Z t (F i))) K :=
      ⟨fun t=>(L.ext t _ (fg i) (fa i)).1,L.loss,fun _=>0,L.loss0,fun _=>AwgnFieldToolkit.le_refl,
        L.lossL,limit_const 0,fun t=>by rw [AwgnFieldToolkit.add_zero];exact (L.ext t _ (fg i) (fa i)).2⟩
    exact relative_score_tail_limit Rl (dot0 L.simpZero (F0 i))
  have vf i : RealConverges (fun t=>dot (V t) (Z t (F i))) 0 := by
    have Rl : RelativeScoreTail (fun t=>dot (V t) (Z t (F i))) (fun t=>dot (Q t) (Z t (F i))) K :=
      ⟨fun t=>(Rr.ext t _ (fg i) (fb i)).1,Rr.loss,fun _=>0,Rr.loss0,fun _=>AwgnFieldToolkit.le_refl,
        Rr.lossL,limit_const 0,fun t=>by rw [AwgnFieldToolkit.add_zero];exact (Rr.ext t _ (fg i) (fb i)).2⟩
    exact relative_score_tail_limit Rl (dot0 Rr.simpZero (F0 i))
  let M : Nat→Fin (f+2)→Fin d→R := fun t=>Fin.cases (U t) (Fin.cases (V t) (fun i=>Z t (F i)))
  have all i j (ne : i≠j) : RealConverges (fun t=>dot (M t i) (M t j)) 0 := by
    revert ne
    refine Fin.cases ?_ (fun a=>?_) i
    · refine Fin.cases (fun h=>False.elim (h rfl)) (fun a _=>?_) j
      exact Fin.cases uv uf a
    · refine Fin.cases (fun _=>?_) (fun b=>?_) j
      · rw [show (fun t=>dot (M t a.succ) (M t 0))=(fun t=>dot (M t 0) (M t a.succ)) from funext (fun t=>dot_comm _ _)]
        exact Fin.cases uv uf a
      · refine Fin.cases (fun h=>?_) (fun a h=>?_) a
        · revert h
          refine Fin.cases (fun h=>False.elim (h rfl)) (fun i _=>vf i) b
        · revert h
          refine Fin.cases (fun _=>?_) (fun b _=>dot0 (F0 a) (F0 b)) b
          rw [show (fun t=>dot (M t a.succ.succ) (M t (0:Fin (f+1)).succ))=
            (fun t=>dot (M t (0:Fin (f+1)).succ) (M t a.succ.succ)) from funext (fun t=>dot_comm _ _)]
          exact vf a
  have H := target_dot_edges_of_compression M (fun _ (_ : Fin 0)=>0) (fun _=>0) all
    (fun _ _ _=>by rw [show dot (fun _ : Fin 0=>(0:R)) (fun _=>0)=0 from AwgnFieldProjection.finSum_zero_size _];
                   exact AwgnFieldToolkit.le_refl)
  simpa only [Nat.sub_zero] using H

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
