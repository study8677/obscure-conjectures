import AWGNPhysicalTriangleGuardRetuneFromActualRates
import AWGNRetuneWithPairedGuardCoverCore
import AWGNThreeBlockRelativeRatioLimit
import AWGNMultistageRegularFullActivation

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (mul_pos le_of_lt div_mul_cancel mul_le_mul_of_nonneg_left)

set_option maxHeartbeats 24000000 in
theorem multistage_card_three_guard_exact_retune_from_actual_rates {a b h d : Nat}
    (hb : b=3) (one second : Fin b) (oneval : one.val=1) (secondval : second.val=2)
    (E : Fin h→Fin d→R) (q v w e : Fin d→R)
    (EI : CoordinateIndependent E) (VI : CoordinateIndependent (tetrahedronRetuneBasis q v w e))
    (Eq : ∀ i,dot (E i) q=0) (Ev : ∀ i,dot (E i) v=0)
    (Ew : ∀ i,dot (E i) w=0) (Ee : ∀ i,dot (E i) e=0)
    (A : Nat→Fin a→Fin d→R) (B : Nat→Fin b→Fin d→R) (C : Nat→Fin 1→Fin d→R)
    (RA : Nat→Fin a→Fin d→R) (RB : Nat→Fin b→Fin d→R) (RC : Nat→Fin 1→Fin d→R)
    (s κ g u I Jj vg : Nat→R) (K : R) (cp' ep' LAB LAC LBC : R)
    (cp : 0<cp') (ep : 0<ep')
    (gp : ∀ t,0<g t) (κp : ∀ t,0<κ t) (up : ∀ t,0<u t) (Ip : ∀ t,0<I t) (Jp : ∀ t,0<Jj t) (vgp : ∀ t,0<vg t)
    (gap : RealConverges (fun t=>g t/κ t) 0)
    (α : Nat→Fin a→R) (β : Nat→Fin b→R) (D : Nat→Fin h→Fin a→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (bp : ∀ t i,0<β t i) (bm : ∀ t,finSum (β t)=1)
    (room : ∀ j i,∃ M:R,0≤M ∧ ∃ N,∀ t,N≤t→realAbs (D t j i/(g t*α t i))≤M)
    (eL : ∀ i j,RealConverges (fun t=>coordinates (RA t) (D t i) j) (E i j))
    (qL : ∀ j,RealConverges (fun t=>u t*coordinates (RB t) (β t) j) (q j))
    (vL : ∀ j,RealConverges (fun t=>I t*RB t one j) (v j))
    (wL : ∀ j,RealConverges (fun t=>Jj t*RB t second j) (w j))
    (gL : ∀ j,RealConverges (fun t=>vg t*RC t 0 j) (e j))
    (xL : ∀ j,RealConverges (fun t=>κ t*coordinates (RA t) (α t) j) (-(cp'*q j+ep'*e j)))
    (fine : RealConverges (fun t=>I t/(u t*β t one)) 0)
    (fineW : RealConverges (fun t=>Jj t/(u t*β t second)) 0)
    (ra : ∀ i,RealConverges (fun t=>s t/(g t*α t i)) 0)
    (rb : ∀ i,RealConverges (fun t=>s t/(u t*β t i)) 0)
    (rc : RealConverges (fun t=>s t/vg t) 0)
    (capA : ∀ t i j,i≠j→dot (A t i) (A t j)≤K)
    (capB : ∀ t i j,i≠j→dot (B t i) (B t j)≤K)
    (capAB : ∀ t i j,dot (A t i) (B t j)≤K)
    (capAC : ∀ t i j,dot (A t i) (C t j)≤K)
    (capBC : ∀ t i j,dot (B t i) (C t j)≤K)
    (ea : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (A t) K i j*α t j/α t i) 0)
    (eb : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (B t) K i j*β t j/β t i) 0)
    (lAB : RealConverges (fun t=>κ t*u t*(K-dot (coordinates (A t) (α t)) (coordinates (B t) (β t)))) LAB)
    (lAC : RealConverges (fun t=>κ t*vg t*(K-dot (coordinates (A t) (α t)) (C t 0))) LAC)
    (lBC : RealConverges (fun t=>u t*vg t*(K-dot (coordinates (B t) (β t)) (C t 0))) LBC) :
    ∃ J : Nat,∃ θ : Nat→Fin ((a+3)+1)→R,
      (∀ t i,0<θ t i) ∧ (∀ t,finSum (θ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*
        zeroSelfDeficit (entryJoin3 (A (t+J)) (fun i=>B (t+J) (Fin.cast hb.symm i)) (C (t+J))) K i j*θ t j/θ t i) 0) ∧
      ∀ t i,dot (joinVectors E (tetrahedronRetuneBasis q v w e) i)
        (coordinates (entryJoin3 (RA (t+J)) (fun i=>RB (t+J) (Fin.cast hb.symm i)) (RC (t+J))) (θ t))=0 := by
  subst b
  have ea0 : one=(1:Fin 3) := Fin.ext oneval
  have eb0 : second=(2:Fin 3) := Fin.ext secondval
  subst one
  subst second
  exact multistage_triangle_guard_exact_retune_from_actual_rates E q v w e EI VI Eq Ev Ew Ee A B C RA RB RC
    s κ g u I Jj vg K cp' ep' LAB LAC LBC cp ep gp κp up Ip Jp vgp gap α β D ap am bp bm room
    eL qL vL wL gL xL fine fineW ra rb rc capA capB capAB capAC capBC ea eb lAB lAC lBC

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
