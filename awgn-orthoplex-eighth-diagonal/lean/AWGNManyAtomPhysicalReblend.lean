import AWGNManyAtomPartialPhysicalCancel
import AWGNPairRegularPriorProbeRows

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos div_mul_cancel)

theorem joined_atom_sum {a b : Nat} (α : Fin a→R) (β : Fin b→R) :
    finSum (Fin.addCases α β)=finSum α+finSum β := by
  rw [AwgnFieldProjection.finSum_partition (m:=a) (k:=b)]
  simp only [Fin.addCases_left,Fin.addCases_right]

theorem joined_atom_coordinates {a b d : Nat}
    (A : Fin a→Fin d→R) (B : Fin b→Fin d→R) (α : Fin a→R) (β : Fin b→R) :
    coordinates (joinVectors A B) (Fin.addCases α β)=
      (fun j=>coordinates A α j+coordinates B β j) := by
  funext j
  rw [coordinates,AwgnFieldProjection.finSum_partition (m:=a) (k:=b)]
  simp only [joinVectors,Fin.addCases_left,Fin.addCases_right]
  rfl

set_option maxHeartbeats 7500000 in
theorem many_atom_prior_physical_reblend {n a h b d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (E : Fin h→Fin d→R) (V : Fin b→Fin d→R)
    (EI : CoordinateIndependent (joinVectors E V))
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin b→Fin d→R)
    (α : Nat→Fin a→R) (D : Nat→Fin h→Fin a→R) (g κ : Nat→R) (z : Nat→Fin b→R)
    (gp : ∀ t,0<g t) (κp : ∀ t,0<κ t) (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (zp : ∀ t i,0<z t i)
    (EL : ∀ i j,RealConverges (fun t=>coordinates (fun l=>orthogonalResidual (W t) (hw t) (A t l)) (D t i) j) (E i j))
    (VL : ∀ i j,RealConverges (fun t=>z t i*orthogonalResidual (W t) (hw t) (B t i) j) (V i j))
    (x : Fin d→R) (c : Fin b→R) (cp : ∀ i,0<c i)
    (anti : x=(fun j=> -(coordinates V c j)))
    (xL : ∀ j,RealConverges (fun t=>κ t*orthogonalResidual (W t) (hw t) (coordinates (A t) (α t)) j) (x j))
    (gap : RealConverges (fun t=>g t/κ t) 0)
    (room : ∀ j i,∃ B:R,0≤B ∧ ∃ N,∀ t,N≤t→realAbs (D t j i/(g t*α t i))≤B) :
    ∃ J : Nat,∃ α' : Nat→Fin a→R,∃ β : Nat→Fin b→R,
      (∀ t i,0<α' t i ∧ α (t+J) i≤2*α' t i ∧ α' t i≤2*α (t+J) i) ∧
      (∀ t i,0<β t i) ∧ (∀ i,RealConverges (fun t=>κ (t+J)*β t i/z (t+J) i) (c i)) ∧
      let raw : Nat→Fin (a+b)→R := fun t=>Fin.addCases (α' t) (β t)
      let N := fun t=>finSum (raw t)
      let θ := fun t i=>raw t i/N t
      let U := fun t=>coordinates (joinVectors (A (t+J)) (B (t+J))) (θ t)
      let P := fun t=>orthogonalResidual (W (t+J)) (hw (t+J)) (U t)
      (∀ t,0<N t ∧ (1/2:R)*(1+finSum (β t))≤N t ∧ N t≤2*(1+finSum (β t))) ∧
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ t i,dot (joinVectors E V i) (P t)=0) ∧
      ∀ j,RealConverges (fun t=>(κ (t+J)*N t)*P t j) 0 := by
  let A0 := fun t i=>orthogonalResidual (W t) (hw t) (A t i)
  let B0 := fun t i=>orthogonalResidual (W t) (hw t) (B t i)
  have rooms := many_atom_signed_room_refine D g κ α gp κp ap gap room
  have pL j : RealConverges (fun t=>κ t*coordinates (A0 t) (α t) j) (x j) := by
    have E t := weighted_projection_residual_commute (W t) (hw t) (A t) (α t)
    simpa only [A0,←E] using xL j
  obtain ⟨J,α',β,aBox,bp,bl,orth,small⟩ := moving_many_atom_partial_physical_cancel E V EI A0 B0 α D κ z κp ap zp
    EL VL x c cp anti pL (fun j i=>⟨2,by grind only,(rooms j i).2⟩)
  let raw : Nat→Fin (a+b)→R := fun t=>Fin.addCases (α' t) (β t)
  let N := fun t=>finSum (raw t)
  let θ := fun t i=>raw t i/N t
  let X := fun t j=>coordinates (A0 (t+J)) (α' t) j+coordinates (B0 (t+J)) (β t) j
  let U := fun t=>coordinates (joinVectors (A (t+J)) (B (t+J))) (θ t)
  let P := fun t=>orthogonalResidual (W (t+J)) (hw (t+J)) (U t)
  have rawP t i : 0<raw t i := Fin.addCases (motive:=fun i=>0<raw t i)
    (fun i=>by simpa only [raw,Fin.addCases_left] using (aBox t i).1)
    (fun i=>by simpa only [raw,Fin.addCases_right] using bp t i) i
  have massB t : 0≤finSum (β t) := AwgnFieldProjection.finSum_nonneg _ (fun i=>le_of_lt (bp t i))
  have massA t :
      (1/2:R)≤finSum (α' t) ∧ finSum (α' t)≤2 := by
    have lo := AwgnFieldProjection.finSum_le (α (t+J)) (fun i=>(2:R)*α' t i) (fun i=>(aBox t i).2.1)
    have hi := AwgnFieldProjection.finSum_le (α' t) (fun i=>(2:R)*α (t+J) i) (fun i=>(aBox t i).2.2)
    rw [AwgnFieldProjection.finSum_scale,am] at lo hi
    constructor <;> grind only
  have bound t : 0<N t ∧ (1/2:R)*(1+finSum (β t))≤N t ∧ N t≤2*(1+finSum (β t)) := by
    have M := massA t
    have B := massB t
    dsimp only [N,raw]
    rw [joined_atom_sum]
    grind only
  have wp t := (bound t).1
  have eqθ t : θ t=(fun i=>(1/N t)*raw t i) := by funext i;dsimp [θ];grind only
  have θ1 t : finSum (θ t)=1 := by
    rw [eqθ,AwgnFieldProjection.finSum_scale]
    change (1/N t)*N t=1
    exact div_mul_cancel (a:=1) (show N t≠0 by have H:=wp t;grind only)
  have PE t : P t=(fun j=>(1/N t)*X t j) := by
    have Q : (fun i=>orthogonalResidual (W (t+J)) (hw (t+J)) (joinVectors (A (t+J)) (B (t+J)) i))=
        joinVectors (A0 (t+J)) (B0 (t+J)) := by
      funext i
      refine Fin.addCases (motive:=fun i=>orthogonalResidual (W (t+J)) (hw (t+J))
        (joinVectors (A (t+J)) (B (t+J)) i)=joinVectors (A0 (t+J)) (B0 (t+J)) i)
        ?_ ?_ i <;> intros <;> simp only [joinVectors,Fin.addCases_left,Fin.addCases_right,A0,B0]
    dsimp only [P,U]
    rw [weighted_projection_residual_commute,Q,eqθ,AwgnFieldProjection.coordinates_scale]
    change (fun j=>(1/N t)*coordinates (joinVectors (A0 (t+J)) (B0 (t+J))) (Fin.addCases (α' t) (β t)) j)=_
    rw [joined_atom_coordinates]
  refine ⟨J,α',β,aBox,bp,bl,bound,(fun t i=>(dual_positive_quantities_nonzero _ _ (rawP t i) (wp t)).2.2.2),θ1,?_,?_⟩
  · intro t i
    change dot (joinVectors E V i) (P t)=0
    rw [PE,dot_scale_right_real,orth,AwgnFieldToolkit.mul_zero]
  · intro j
    have Eq t : (κ (t+J)*N t)*P t j=κ (t+J)*X t j := by
      rw [PE]
      have D := div_mul_cancel (a:=1) (show N t≠0 by have H:=wp t;grind only)
      grind only
    change RealConverges (fun t=>(κ (t+J)*N t)*P t j) 0
    simpa only [Eq] using small j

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
