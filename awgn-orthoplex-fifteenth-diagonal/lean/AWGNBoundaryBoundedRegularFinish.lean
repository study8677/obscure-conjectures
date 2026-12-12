import AWGNScaledBoundaryReceiverRecovery
import AWGNEighthSpanningRegularCompact

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

set_option maxHeartbeats 4600000 in
theorem bounded_regular_boundary_after_scaled_transfer {n h d k : Nat}
    (W : Nat→Fin n→Fin (h+d)→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Head : Fin h→Fin (h+d)→R) (HI : CoordinateIndependent Head)
    (V : Fin d→Fin (h+d)→R) (VI : CoordinateIndependent V)
    (Vn : ∀ i j,dot (Head i) (V j)=0) (off : ∀ i j,i≠j→dot (V i) (V j)≤0)
    (U : Nat→Fin (h+d)→R) (F : Nat→Fin k→Fin (h+d)→R)
    (κ : Nat→R) (K L : R) (x : Fin (h+d)→R) (f : Fin k→Fin (h+d)→R)
    (κ0 : ∀ t,0≤κ t) (κL : RealConverges κ L) (Lp : 0<L)
    (cap : ∀ t i,dot (U t) (F t i)≤K)
    (pL : ∀ j,RealConverges (fun t=>κ t*orthogonalResidual (W t) (hw t) (U t) j) (x j))
    (fL : ∀ i j,RealConverges (fun t=>F t i j) (f i j))
    (Xn : ∀ i,dot (Head i) x=0) (Fn : ∀ i j,dot (Head i) (f j)=0)
    (vx : ∀ i,dot (V i) x≤0) (vf : ∀ i j,dot (V i) (f j)≤0)
    (err : ∀ i,∃ e h : Nat→R,(∀ t,0≤e t) ∧ (∀ t,0≤h t) ∧ RealConverges e 0 ∧ RealConverges h 0 ∧
      ∀ t,realAbs (κ t*(dot (U t) (F t i)-dot (orthogonalResidual (W t) (hw t) (U t))
      (orthogonalResidual (W t) (hw t) (F t i))))≤e t*(κ t*(K-dot (U t) (F t i)))+h t) :
    HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (F t)) := by
  let y := fun j=>x j/L
  have Eq : y=(fun j=>(1/L)*x j) := by funext j;dsimp [y];grind only
  have yn i : dot (Head i) y=0 := by rw [Eq,dot_scale_right_real,Xn,AwgnFieldToolkit.mul_zero]
  have Vy i : dot (V i) y≤0 := by
    rw [Eq,dot_scale_right_real]
    have H:=mul_nonneg (le_of_lt (inverse_positive_of_positive _ Lp)) (show 0≤ -(dot (V i) x) by have U:=vx i;grind only)
    grind only
  have UF i : RealConverges (fun t=>dot (U t) (F t i)) (dot y (f i)) := by
    obtain ⟨e,h,e0,h0,eL,hL,er⟩ := err i
    have P := (scaled_boundary_finite_receiver_limit W hw U (fun t=>F t i) κ e h K L x (f i)
      κ0 κL e0 h0 eL hL (fun t=>cap t i) pL (fL i) er).2.2 Lp
    have E : dot y (f i)=dot x (f i)/L := by rw [Eq,dot_scale_left_real];grind only
    rwa [←E] at P
  let M : Nat→Fin (k+1)→Fin (h+d)→R := fun t=>Fin.cases (U t) (F t)
  let z : Fin (k+1)→Fin (h+d)→R := Fin.cases y f
  apply bounded_macro_spanning_regular_clique Head HI V VI Vn off M z
  · exact fun i j=>Fin.cases (yn i) (Fn i) j
  · exact fun i j=>Fin.cases (Vy i) (vf i) j
  · intro i j
    refine Fin.cases (fun j=>?_) (fun i j=>?_) i j
    · exact Fin.cases (fun ne=>False.elim (ne rfl)) (fun j _=>UF j) j
    · refine Fin.cases (fun _=>?_) (fun j _=>?_) j
      · simpa only [M,z,Fin.cases_succ,Fin.cases_zero,dot_comm (F _ i),dot_comm (f i)] using UF i
      · have P := limit_dot _ _ _ _ (fL i) (fL j)
        simpa only [M,z,Fin.cases_succ] using P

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
