import AWGNSubreceiverSelector

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates finSum coordinates CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

/-- A uniform projection budget for two independently balanced heavy groups. -/
theorem physical_owned_group_and_receiver_budget {m d n a b : Nat}
    (W : Fin n→Fin d→R) (hW : CoordinateIndependent W)
    (owner : Fin n→CentroidBlock m) (z : CentroidBlock m→Fin d→R)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m) (disj : ∀ i j,A i≠B j)
    (α : Fin a→R) (β : Fin b→R) (j0 : Fin b) (LA LB M K s S G H Q : R)
    (s0 : 0≤s) (S0 : 0≤S) (G0 : 0≤G) (H0 : 0≤H) (Q0 : 0≤Q)
    (a0 : 0≤LA) (b0 : 0≤LB) (M0 : 0≤M)
    (α0 : ∀ i,0≤α i) (α1 : finSum α=1) (β0 : ∀ i,0≤β i) (β1 : finSum β=1)
    (bal : ∀ i,centroidRawProfile (z (A i))≤LA*α i)
    (balB : ∀ i,centroidRawProfile (z (B i))≤LB*β i)
    (free : ∀ j,(∀ i,owner j≠A i)→(∀ i,owner j≠B i)→centroidRawProfile (z (owner j))≤M)
    (upper : ∀ i j,dot (z (A i)) (z (B j))≤K)
    (gsharp : ∀ i j,owner i≠owner j→realAbs (axisDefect W i j)≤(G*(s*s))*(K-dot (z (owner i)) (z (owner j))))
    (xsharp : ∀ i j,owner j≠A i→realAbs (dot (W j) (z (A i)))≤(S*s)*(K-dot (z (owner j)) (z (A i))))
    (ysharp : ∀ i j,owner i≠B j→realAbs (dot (W i) (z (B j)))≤(S*s)*(K-dot (z (owner i)) (z (B j))))
    (gcoarse : ∀ i j,realAbs (axisDefect W i j)≤(H*(s*s))*centroidRawProfile (z (owner i))*centroidRawProfile (z (owner j)))
    (xcoarse : ∀ i j,realAbs (dot (z (A i)) (W j))≤(Q*s)*centroidRawProfile (z (A i))*centroidRawProfile (z (owner j)))
    (ycoarse : ∀ i j,realAbs (dot (z (B i)) (W j))≤(Q*s)*centroidRawProfile (z (B i))*centroidRawProfile (z (owner j)))
    (small : (H*(s*s))*finSum (fun i=>centroidRawProfile (z (owner i))*centroidRawProfile (z (owner i)))≤1/2) :
    let U := coordinates (fun i=>z (A i)) α
    let V := coordinates (fun i=>z (B i)) β
    let Qb := Q*finSum (fun i=>β i*centroidRawProfile (z (B i)))
    let SB0 := finSum (fun i=>centroidRawProfile (z (owner i))*centroidRawProfile (z (owner i)))
    let P := 2*(Q*finSum (fun i=>α i*centroidRawProfile (z (A i))))
    let aa := s*s*P*((n:R)*LA)
    let bb := s*s*Qb*((n:R)*LB)
    let rr := H*(s*s)*((n:R)*SB0)
    let ff := s*s*P*Qb*((n:R)*(M*M))
    let Err := (S*aa+2*bb*(S+G*aa))*(K-dot U V)+ff*(1+2*rr)
    realAbs (dot U V-dot (orthogonalResidual W hW U) (orthogonalResidual W hW V))≤Err ∧
    realAbs (β j0*(dot U (z (B j0))-dot (orthogonalResidual W hW U)
      (orthogonalResidual W hW (z (B j0)))))≤Err := by
  intro U V Qb SB0 P aa bb rr ff Err
  have fin := physical_owned_two_groups_budget W hW owner z A B disj α β LA LB M K s S G H Q
    s0 S0 G0 H0 Q0 a0 b0 M0 α0 α1 β0 β1 bal balB free upper gsharp xsharp ysharp gcoarse xcoarse ycoarse small
  refine ⟨fin,?_⟩
  let θ := receiverRestriction β j0
  have sub := physical_owned_two_groups_subreceiver_budget W hW owner z A B disj α β θ LA LB M K s S G H Q
    s0 S0 G0 H0 Q0 a0 b0 M0 α0 α1 β0 β1
    (fun j=>(receiver_restriction_range β j0 j (β0 j)).1)
    (fun j=>(receiver_restriction_range β j0 j (β0 j)).2)
    bal balB free upper gsharp xsharp ysharp gcoarse xcoarse ycoarse small
  dsimp only at sub
  have E : coordinates (fun i=>z (B i)) θ=fun i=>β j0*z (B j0) i :=
    receiver_restriction_coordinates _ _ _
  rw [E,fixed_frame_residual_scale,dot_scale_right_real,dot_scale_right_real] at sub
  have eq : β j0*dot U (z (B j0))-β j0*dot (orthogonalResidual W hW U)
        (orthogonalResidual W hW (z (B j0))) =
      β j0*(dot U (z (B j0))-dot (orthogonalResidual W hW U)
        (orthogonalResidual W hW (z (B j0)))) := by grind only
  rwa [eq] at sub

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
