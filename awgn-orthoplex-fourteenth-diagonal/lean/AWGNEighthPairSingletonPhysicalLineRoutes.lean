import AWGNEighthCoupledPhysicalLineFrame
import AWGNResidualReceiverProjectionIrrelevant
import AWGNEighthPhysicalTwoPairsExteriorCovering

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

set_option maxHeartbeats 6300000 in
theorem eighth_pair_singleton_physical_line_routes_after_balance {m n k : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j)) (WI : CoordinateIndependent W0)
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (o : Fin n→CentroidBlock m)
    (good : CentroidBlock m→Prop) (s : Nat→R)
    (K H Q S G : R) (K0 : 0≤K) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A B : Fin 2→CentroidBlock m) (D : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (Θ β : Nat→Fin 2→R) (μ eps κ u : Nat→R) (rawWeight : Nat→Fin 5→R) (L M : R)
    (a b c x y : Fin (n+4)→R) (v : Fin 2→Fin (n+4)→R) (f : Fin k→Fin (n+4)→R)
    (QB : Nat→Fin (n+4)→R)
    (Bpack : ExteriorPairCoveringProjectedPacket W Z o good B β s u K M y QB)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0) (ep0 : ∀ t,0≤eps t) (epL : RealConverges eps 0)
    (κ0 : ∀ t,0≤κ t) (κL : RealConverges κ L) (L0 : 0≤L)
    (up : ∀ t,0<u t) (uL : RealConverges u M) (M0 : 0≤M)
    (tp : ∀ t i,0≤Θ t i) (mp : ∀ t,0≤μ t) (mass : ∀ t,finSum (Θ t)+μ t=1)
    (rho : R) (rhop : 0<rho) (b0 : v 0=b) (b1 : ∀ j,v 1 j= -(rho*b j))
    (an : ∀ i,dot (W0 i) a=0) (bn : ∀ i,dot (W0 i) b=0) (cn : ∀ i,dot (W0 i) c=0)
    (ap : 0<dot a a) (bp : 0<dot b b) (cp : 0<dot c c)
    (ab : dot a b=0) (ac : dot a c=0) (bc : dot b c=0)
    (yn : ∀ i,dot (W0 i) y=0) (ya : dot a y=0) (yb : dot b y=0) (yc : dot c y=0)
    (fn : ∀ j i,dot (W0 i) (f j)=0) (fa : ∀ i,dot a (f i)=0) (fb : ∀ i,dot b (f i)=0) (fc : ∀ i,dot c (f i)=0)
    (xnz : L=0→0<dot x x) (ynz : M=0→0<dot y y)
    (fg : ∀ i,good (F i)) (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j)) :
    let hw := fr.2.2.2.2.2.2.2.1
    let tail : Fin 3→CentroidBlock m := Fin.cases D B
    let lab := pairSingletonJoin A tail
    let U := fun t j=>coordinates (fun i=>Z t (A i)) (Θ t) j+μ t*Z t D j
    let V := fun t=>coordinates (fun i=>Z t (B i)) (β t)
    let P := fun t=>orthogonalResidual (W t) (hw t) (U t)
    let Q := fun t=>orthogonalResidual (W t) (hw t) (V t)
    let z := fun t i=>compactSiteWeight (fun _ : Fin 1=> Z t (B i)) 0
    let X := fun t=>projectionCoefficients (W t) (hw t) (U t)
    let Rraw := fun t i=>Z t (F i)
    (∀ i,good (lab i)) → Function.Injective lab → (∀ i j,F i≠lab j) →
    (∀ E,good E→(∀ i,E≠lab i)→∃ y : Fin (n+4)→AwgnCompletion.RatCompletion,∀ j,RealConverges (fun t=>Z t E j) (y j)) →
    (∀ t i,pairSingletonActive i=true→rawWeight t i=pairSingletonRawWeights Θ μ t i) →
    (∀ t r,realAbs (X t r)≤eps t*(match virtualOwnerTag lab (o r) with | some i=>rawWeight t i/s t | none=>1)) →
    (∀ t,dot a (P t)=0 ∧ dot c (P t)=0) →
    (∀ i,RealConverges (fun t=>z t i) 0) →
    (∀ i j,RealConverges (fun t=>z t i*orthogonalResidual (W t) (hw t) (Z t (B i)) j) (v i j)) →
    (∀ j,RealConverges (fun t=>κ t*P t j) (x j)) →
    (∀ j,RealConverges (fun t=>u t*Q t j) (y j)) →
    RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K →
    HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (Fin.cases (V t) (Rraw t))) ∨
    HasTargetDotEdges (k+1) (fun t=>Fin.cases (U t) (Rraw t)) ∨
    HasTargetDotEdges (k+1) (fun t=>Fin.cases (V t) (Rraw t)) ∨
    (L=0 ∧ M=0 ∧ dot x y<0 ∧ ∀ i j,f i j=0) := by
  intro hw tail lab U V P Qf z X Rf gl inj fd finite wg coef zero zL vL xL yL UV
  obtain ⟨Bpol,_,UF⟩ := eighth_pair_singleton_normalized_atoms_and_finite_cross W Z o good s K H Q S G K0 fr
    A B D Θ μ eps κ rawWeight L x v sp sL ep0 epL κ0 κL tp mp mass gl inj finite wg coef zL vL xL
  obtain ⟨headI,norm⟩ := eighth_coupled_physical_union_line W0 a b c WI an bn cn ap bp cp ab ac bc
  have xa : dot a x=0 := fixed_probe_scaled_limit_perpendicular a x P κ xL (fun t=>(zero t).1)
  have xc : dot c x=0 := fixed_probe_scaled_limit_perpendicular c x P κ xL (fun t=>(zero t).2)
  have xb : dot b x=0 := pair_opposite_polar_zero x b (v 1) rho rhop b1 (by rw [←b0];exact Bpol 0) (Bpol 1)
  have xn : ∀ j,dot (W0 j) x=0 := moving_normal_scaled_residual_perpendicular W W0 P κ x WL xL
    (fun t i=>orthogonal_residual_spec _ _ _ i)
  have Bd i j : F i≠B j := by rw [←pair_singleton_B_slot A B D j];exact fd i _
  have rawCap t i : dot (U t) (Rf t i)≤K := by
    have Cp := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have ACap j : dot (Z t (A j)) (Z t (F i))≤K := by
      have nr : F i≠A j := by
        refine Fin.cases ?_ (fun r=>?_) j
        · exact fd i 0
        · have E : r.succ=(1:Fin 2) := Fin.ext (by have H:=r.isLt;change r.val+1=1;omega)
          rw [E];exact fd i 1
      have ag : good (A j) := by
        refine Fin.cases ?_ (fun r=>?_) j
        · exact gl 0
        · have E : r.succ=(1:Fin 2) := Fin.ext (by have H:=r.isLt;change r.val+1=1;omega)
          rw [E];exact gl 1
      exact Cp t _ _ ag (fg i) (Ne.symm nr)
    have DCap : dot (Z t D) (Z t (F i))≤K := Cp t _ _ (gl 2) (fg i) (Ne.symm (fd i 2))
    have P : dot (coordinates (fun j=>Z t (A j)) (Θ t)) (Z t (F i))≤K*finSum (Θ t) := by
      rw [dot_comm _ (Z t (F i)),AwgnFieldProjection.dot_coordinates,
        ←AwgnFieldProjection.finSum_scale]
      apply AwgnFieldProjection.finSum_le
      intro j
      rw [dot_comm (Z t (F i))]
      have S := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (ACap j) (tp t j)
      grind only
    change dot (fun j=>coordinates (fun l=>Z t (A l)) (Θ t) j+μ t*Z t D j) (Z t (F i))≤K
    rw [dot_add_left_real,dot_scale_left_real]
    have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left DCap (mp t)
    have M := mass t
    calc
      _ ≤ K*finSum (Θ t)+μ t*K := by grind only
      _ = K*(finSum (Θ t)+μ t) := by grind only
      _ = K := by rw [M];grind only
  have finiteUF i := UF (F i) (fg i) (fd i)
  have reduced i :
      ∃ e h : Nat→AwgnCompletion.RatCompletion,(∀ t,0≤e t) ∧ (∀ t,0≤h t) ∧ RealConverges e 0 ∧ RealConverges h 0 ∧
      ∀ t,realAbs (κ t*(dot (U t) (Rf t i)-dot (P t) (Rf t i)))≤e t*(κ t*(K-dot (U t) (Rf t i)))+h t := by
    simpa only [P,dot_residual_with_raw_or_projected] using finiteUF i
  exact eighth_coupled_line_score_routes _ headI U V P Qf QB Rf Rf κ u K L M x y f
    κ0 (fun t=>le_of_lt (up t)) L0 M0 κL uL xL yL Bpack.1 (norm x xn xa xb xc) (norm y yn ya yb yc)
    (fun i=>norm _ (fn i) (fa i) (fb i) (fc i)) xnz ynz fl fl UV
    (fun i=>Bpack.2.2.1 (F i) (fg i) (Bd i)) rawCap reduced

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
