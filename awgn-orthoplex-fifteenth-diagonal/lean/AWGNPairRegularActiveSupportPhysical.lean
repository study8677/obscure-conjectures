import AWGNRegularSupportWeightExtension
import AWGNSpanningRegularPairSupportBalance
import AWGNPairRegularFullSupportRawLower
import AWGNNormalizedPhysicalPairPacket

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos)

set_option maxHeartbeats 10500000 in
theorem pair_regular_active_support_physical_balance {n b r d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (A : Nat→Fin 2→Fin d→R) (B : Nat→Fin b→Fin d→R) (V : Fin b→Fin d→R)
    (S : Fin r→Fin b) (Si : Function.Injective S)
    (a x : Fin d→R) (c : Fin r→R) (cp : ∀ i,0<c i)
    (ant : x=(fun j=> -(coordinates (fun i=>V (S i)) c j)))
    (E : Fin (r+1)→Fin d→R) (Ei : CoordinateIndependent E)
    (E0 : ∀ j,E 0 j=a j/dot a a) (ES : ∀ i,E i.succ=V (S i))
    (s w : Nat→R) (z : Nat→Fin b→R) (α : Nat→Fin 2→R)
    (wp : ∀ t,0<w t) (zp : ∀ t i,0<z t i)
    (am : ∀ t,finSum (α t)=1)
    (PA : normalizedPhysicalPairPacket W hw A s α w a x)
    (vL : ∀ i j,RealConverges (fun t=>z t i*orthogonalResidual (W t) (hw t) (B t i) j) (V i j)) :
    ∃ J : Nat,∃ α' : Nat→Fin 2→R,∃ β βhat : Nat→Fin b→R,∃ C : Fin b→R,
      (∀ t i,0<α' t i ∧ α (t+J) i≤2*α' t i ∧ α' t i≤2*α (t+J) i) ∧
      (∀ t i,0≤β t i ∧ β t i≤βhat t i ∧ 0<βhat t i) ∧
      (∀ t i,(∀ j,S j≠i)→β t i=0) ∧ (∀ t i,βhat t (S i)=β t (S i)) ∧ (∀ i,0<C i) ∧
      (∀ i,RealConverges (fun t=>w (t+J)*βhat t i/z (t+J) i) (C i)) ∧
      let raw := fun t=>pairRegularSites (α' t) (β t)
      let θ := fun t i=>raw t i/finSum (raw t)
      let U := fun t=>coordinates (pairRegularSites (A (t+J)) (B (t+J))) (θ t)
      let P := fun t=>orthogonalResidual (W (t+J)) (hw (t+J)) (U t)
      (∀ t,finSum (θ t)=1) ∧
      (∀ t i,dot (E i) (P t)=0) ∧ (∀ j,RealConverges (fun t=>w (t+J)*P t j) 0) ∧
      (∀ j,RealConverges (fun t=>(w (t+J)*finSum (raw t))*P t j) 0) := by
  let A0 := fun t i=>orthogonalResidual (W t) (hw t) (A t i)
  let B0 := fun t i=>orthogonalResidual (W t) (hw t) (B t i)
  let a0 := fun j=>a j/dot a a
  let V0 := fun i=>V (S i)
  have EE : Fin.cases a0 V0=E := by
    funext i
    refine Fin.cases (funext (fun j=>(E0 j).symm)) (fun i=>(ES i).symm) i
  have EEi : CoordinateIndependent (Fin.cases a0 V0) := by rwa [EE]
  obtain ⟨ap,pL,_,_,δ,_,dL,room⟩ := PA
  obtain ⟨J,α',b,box,bp,bL,orth,zero⟩ := physical_pair_regular_support_probe_balance
    a0 V0 EEi A0 (fun t i=>B0 t (S i)) α δ w (fun t i=>z t (S i)) ap wp (fun t i=>zp t (S i))
    dL (fun i=>vL (S i)) x c cp ant pL room
  obtain ⟨β,βhat,C,defs,βpos,βA,βB,Cp,CL⟩ := regular_support_virtual_mask_weights S Si b
    (fun t=>w (t+J)) (fun t=>z (t+J)) c bp (fun t=>wp _) (fun t=>zp _) cp bL
  let raw := fun t=>pairRegularSites (α' t) (β t)
  let N := fun t=>finSum (raw t)
  let θ := fun t i=>raw t i/N t
  let U := fun t=>coordinates (pairRegularSites (A (t+J)) (B (t+J))) (θ t)
  let P := fun t=>orthogonalResidual (W (t+J)) (hw (t+J)) (U t)
  have norm t := pair_regular_masked_normalization (α (t+J)) (α' t) (β t) (βhat t) (am _)
    (fun i=>(box t i).1) (fun i=>(βpos t i).1) (fun i=>(βpos t i).2.2) (fun i=>(βpos t i).2.1)
    (fun i=>(box t i).2.1) (fun i=>(box t i).2.2)
  have actual t : coordinates (B0 (t+J)) (β t)=coordinates (fun i=>B0 (t+J) (S i)) (b t) := by
    have E : β t=extendRegularWeight S (b t) := funext (defs t)
    rw [E,extend_regular_weight_coordinates]
  have PE t : P t=(fun j=>(1/N t)*(coordinates (A0 (t+J)) (α' t) j+
        coordinates (fun i=>B0 (t+J) (S i)) (b t) j)) := by
    have X : θ t=(fun i=>(1/N t)*raw t i) := by funext i;dsimp only [θ];grind only
    have Z : (fun i=>orthogonalResidual (W (t+J)) (hw (t+J)) (pairRegularSites (A (t+J)) (B (t+J)) i))=
        pairRegularSites (A0 (t+J)) (B0 (t+J)) := by
      funext i
      refine Fin.addCases (motive:=fun i=>orthogonalResidual (W (t+J)) (hw (t+J))
        (pairRegularSites (A (t+J)) (B (t+J)) i)=pairRegularSites (A0 (t+J)) (B0 (t+J)) i) ?_ ?_ i
      · intro i
        change orthogonalResidual (W (t+J)) (hw (t+J)) (pairRegularSites (A (t+J)) (B (t+J)) (pairRegularA i))=
          pairRegularSites (A0 (t+J)) (B0 (t+J)) (pairRegularA i)
        simp only [A0,pairRegular_A]
      · intro i
        change orthogonalResidual (W (t+J)) (hw (t+J)) (pairRegularSites (A (t+J)) (B (t+J)) (pairRegularB i))=
          pairRegularSites (A0 (t+J)) (B0 (t+J)) (pairRegularB i)
        simp only [B0,pairRegular_B]
    dsimp only [P,U]
    rw [weighted_projection_residual_commute,Z,X,AwgnFieldProjection.coordinates_scale]
    have K := pair_regular_coordinates (A0 (t+J)) (B0 (t+J)) (α' t) (β t)
    funext j
    have H := congrFun K j
    change (1/N t)*coordinates (pairRegularSites (A0 (t+J)) (B0 (t+J))) (raw t) j=_
    rw [show coordinates (pairRegularSites (A0 (t+J)) (B0 (t+J))) (raw t) j=
      coordinates (A0 (t+J)) (α' t) j+coordinates (B0 (t+J)) (β t) j from H,actual]
  refine ⟨J,α',β,βhat,C,box,βpos,(fun t i e=>(βB t i e).1),(fun t i=>(βA t i).2.trans (βA t i).1.symm),Cp,CL,(fun t=>(norm t).2.2.2.2.2.2.2.2),?_,?_,?_⟩
  · intro t i
    change dot (E i) (P t)=0
    have ee : E i=Fin.cases a0 V0 i := (congrFun EE i).symm
    rw [ee,PE,dot_scale_right_real,orth,AwgnFieldToolkit.mul_zero]
  · intro j
    let u := fun t=>w (t+J)*(coordinates (A0 (t+J)) (α' t) j+coordinates (fun i=>B0 (t+J) (S i)) (b t) j)
    have U0 : RealConverges u 0 := zero j
    have inv : ∃ T : Nat,∀ t,T≤t→0≤1/N t ∧ 1/N t≤2 := by
      refine ⟨0,fun t _=>?_⟩
      have np : 0<N t := (norm t).1
      have nL : (1/2:R)≤N t := (norm t).2.1
      have I := inverse_positive_of_positive _ np
      refine ⟨le_of_lt I,?_⟩
      apply positive_scale_le_cancel np
      have C := AwgnFieldToolkit.div_mul_cancel (a:=1) (show N t≠0 by grind only)
      have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left nL (show (0:R)≤2 by grind only)
      grind only
    have lim := vanishing_times_eventually_bounded_nonnegative u (fun t=>1/N t) 2 (by grind only) U0 inv
    have Eq t : u t*(1/N t)=w (t+J)*P t j := by rw [PE];dsimp [u];grind only
    simpa only [Eq] using lim
  · intro j
    have Eq t : (w (t+J)*N t)*P t j=w (t+J)*(coordinates (A0 (t+J)) (α' t) j+
        coordinates (fun i=>B0 (t+J) (S i)) (b t) j) := by
      have np : 0<N t := (norm t).1
      have M := AwgnFieldToolkit.div_mul_cancel (a:=1) (show N t≠0 by grind only)
      rw [PE]
      grind only
    change RealConverges (fun t=>(w (t+J)*N t)*P t j) 0
    simpa only [Eq] using (zero j)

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
