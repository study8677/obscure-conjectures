import AWGNPhysicalASRawProjection
import AWGNFiniteOwnerCoefficientTail

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left le_trans)

set_option maxHeartbeats 2000000 in
theorem two_block_external_projection_coarse {a b d : Nat}
    (W : Fin (a+b)→Fin d→R) (R0 e : Fin d→R) (hW : CoordinateIndependent W)
    (N : Fin (a+b)→R) (α : Fin a→R) (β : Fin b→R)
    (Ma Mb LA LB H F s p0 : R)
    (h0 : 0≤H) (s0 : 0≤s) (F0 : 0≤F) (mA : 0≤Ma*LA) (mB : 0≤Mb*LB)
    (N0 : ∀ i,0≤N i) (αp : ∀ i,0<α i) (βp : ∀ j,0<β j)
    (NA : ∀ i,N (Fin.castAdd b i)≤LA*α i) (NB : ∀ j,N (Fin.natAdd a j)≤LB*β j)
    (g : ∀ i,realAbs (dot e (W i))≤(H*(s*s))*F*N i)
    (base : realAbs (dot e R0)≤p0) :
    let c := projectionCoefficients W hW R0
    (∀ i,realAbs (c (Fin.castAdd b i))≤Ma/α i) →
    (∀ j,realAbs (c (Fin.natAdd a j))≤Mb/β j) →
    realAbs (dot e (orthogonalResidual W hW R0))≤p0+(((a+b:Nat):R)*H*F)*(s*s*(Ma*LA+Mb*LB)) := by
  intro c A B
  let cA := fun i : Fin a=>c (Fin.castAdd b i)
  let cB := fun j : Fin b=>c (Fin.natAdd a j)
  have Ce : c=Fin.addCases cA cB := by
    funext i
    refine Fin.addCases (motive:=fun i=>c i=_) (fun i=>?_) (fun j=>?_) i
    · simp only [Fin.addCases_left,cA]
    · simp only [Fin.addCases_right,cB]
  let WA := fun i : Fin a=>W (Fin.castAdd b i)
  let WB := fun j : Fin b=>W (Fin.natAdd a j)
  have ca := merged_correction_coarse_exterior WA e cA (fun i=>N (Fin.castAdd b i)) α
    Ma LA F H s h0 s0 F0 (fun i=>N0 _) αp NA A (fun i=>g _)
  have cb := merged_correction_coarse_exterior WB e cB (fun i=>N (Fin.natAdd a i)) β
    Mb LB F H s h0 s0 F0 (fun i=>N0 _) βp NB B (fun j=>g _)
  have A0 : (a:R)≤((a+b:Nat):R) := by have n := nat_real_nonnegative b;grind only
  have B0 : (b:R)≤((a+b:Nat):R) := by have n := nat_real_nonnegative a;grind only
  have C0 := mul_nonneg (mul_nonneg h0 (mul_nonneg s0 s0)) F0
  have A1 := mul_le_mul_of_nonneg_left A0 (mul_nonneg C0 mA)
  have B1 := mul_le_mul_of_nonneg_left B0 (mul_nonneg C0 mB)
  change realAbs (dot e (fun j=>R0 j-coordinates W c j))≤_
  rw [AwgnFieldProjection.dot_sub,Ce,coordinates_of_two_row_parts]
  have Dot : dot e (fun j=>coordinates WA cA j+coordinates WB cB j)=
      dot e (coordinates WA cA)+dot e (coordinates WB cB) := by
    rw [dot_comm e,dot_add_left_real,dot_comm (coordinates WA cA),dot_comm (coordinates WB cB)]
  rw [Dot]
  have X := realAbs_bounds (dot e R0)
  have Y := realAbs_bounds (dot e (coordinates WA cA))
  have Z := realAbs_bounds (dot e (coordinates WB cB))
  conv => lhs; unfold realAbs
  split <;> grind only

theorem finite_AS_outer_receiver_charge_limit
    (p c s testRate Ma Mb LA LB : Nat→R) (H F Clim : R)
    (s0 : ∀ t,0≤s t) (F0 : 0≤F) (test0 : ∀ t,0≤testRate t)
    (sL : RealConverges s 0) (testL : RealConverges testRate Clim)
    (test : ∀ t,realAbs (c t)≤s t*testRate t)
    (free : RealConverges (fun t=>s t*s t*s t*(Ma t*LA t+Mb t*LB t)) 0)
    (point : ∀ t,realAbs (p t)≤(H*s t)+(F*(s t*s t*(Ma t*LA t+Mb t*LB t)))) :
    RealConverges (fun t=>p t*c t) 0 := by
  apply exterior_finite_row_product_vanishes p c s (fun _=>F) testRate
    (fun t=>H*s t) (fun t=>s t*s t*(Ma t*LA t+Mb t*LB t)) F Clim s0
    (fun _=>F0) test0 sL (limit_const F) testL (dual_scale_const_limit _ H sL) _ point test
  have F : (fun t=>s t*(s t*s t*(Ma t*LA t+Mb t*LB t)))=
      (fun t=>s t*s t*s t*(Ma t*LA t+Mb t*LB t)) := funext (fun t=>by grind only)
  rwa [F]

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
