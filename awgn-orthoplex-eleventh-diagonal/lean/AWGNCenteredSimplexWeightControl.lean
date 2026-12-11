import AWGNCenteredSimplexCalibration
import AWGNGeneralPhysicalOppositeTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnFieldToolkit (mul_pos le_of_lt mul_le_mul_of_nonneg_left)

noncomputable def simplexCenteredAdjust {a : Nat} (α I c : Fin a→R) (w r : R) : Fin a→R :=
  fun i=>r*α i+simplexCenterWeight α (fun j=>c j*I j) i/w

theorem simplex_centered_adjust_sum {a : Nat}
    (α I c : Fin a→R) (w r : R) (wp : 0<w) (mass : finSum α=1) :
    finSum (simplexCenteredAdjust α I c w r)=r := by
  let δ := simplexCenterWeight α (fun j=>c j*I j)
  have EQ : (fun i=>δ i/w)=(fun i=>(1/w)*δ i) := by funext i;grind only
  change finSum (fun i=>r*α i+δ i/w)=r
  rw [AwgnFieldProjection.finSum_add,AwgnFieldProjection.finSum_scale,
    EQ,AwgnFieldProjection.finSum_scale,mass,simplex_center_weight_has_zero_sum α _ mass]
  have H:=wp
  grind only

theorem simplex_centered_adjust_coordinates {a d : Nat}
    (P : Fin a→Fin d→R) (α I c : Fin a→R) (w r : R) (wp : 0<w) (j : Fin d) :
    w*coordinates P (simplexCenteredAdjust α I c w r) j =
      r*(w*coordinates P α j)+coordinates (simplexCenterColumns P α I) c j := by
  let δ := simplexCenterWeight α (fun j=>c j*I j)
  have E : simplexCenteredAdjust α I c w r=(fun i=>r*α i+(1/w)*δ i) := by
    funext i
    unfold simplexCenteredAdjust δ
    grind only
  rw [E,coordinates_add_coefficients,AwgnFieldProjection.coordinates_scale,
    AwgnFieldProjection.coordinates_scale,simplex_center_coordinate_identity]
  have Q := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show w≠0 by grind only)
  grind only

theorem simplex_centered_adjust_comparable_eventually {a : Nat}
    (α I h : Nat→Fin a→R) (w r : Nat→R) (r₀ : R) (rp : 0<r₀)
    (ap : ∀ t i,0<α t i) (wp : ∀ t,0<w t)
    (normRoom : ∀ i,RealConverges (fun t=>I t i/w t) 0)
    (fineRoom : ∀ i,RealConverges (fun t=>I t i/(w t*α t i)) 0)
    (hL : ∀ i,RealConverges (fun t=>h t i) 0) (rL : RealConverges r r₀) :
    ∃ N,∀ t,N≤t→0<r t ∧
      ∀ i,0<simplexCenteredAdjust (α t) (I t) (h t) (w t) (r t) i ∧
        r t*α t i≤2*simplexCenteredAdjust (α t) (I t) (h t) (w t) (r t) i ∧
        simplexCenteredAdjust (α t) (I t) (h t) (w t) (r t) i≤2*(r t*α t i) := by
  let x := fun t i=>simplexCenterWeight (α t) (fun j=>h t j*I t j) i/(w t*α t i)
  have xL : ∀ i,RealConverges (fun t=>x t i) 0 :=
    simplex_center_weight_ratio_tends_zero α I h w (fun _=>0) ap wp normRoom fineRoom hL
  obtain ⟨Nr,Rr⟩ := rL (r₀/2) (by grind only)
  have little i : ∃ N,∀ t,N≤t→x t i - 0 <r₀/4 ∧ 0 - x t i<r₀/4 :=
    xL i (r₀/4) (by grind only)
  obtain ⟨Nx,Rx⟩ := general_finite_common_tail _ little
  refine ⟨Nr+Nx,fun t ht=>?_⟩
  obtain ⟨_,hr⟩ := Rr t (by omega)
  have rt : 0<r t := by grind only
  refine ⟨rt,fun i=>?_⟩
  obtain ⟨xp,xn⟩ := Rx t (by omega) i
  have A := ap t i
  have low : r t/2<r t+x t i := by grind only
  have up : r t+x t i<2*r t := by grind only
  have v := mul_pos (show 0<r t+x t i by grind only) A
  have lo := mul_le_mul_of_nonneg_left (le_of_lt low) (le_of_lt A)
  have hi := mul_le_mul_of_nonneg_left (le_of_lt up) (le_of_lt A)
  let q := simplexCenterWeight (α t) (fun j=>h t j*I t j) i
  have n0 : w t*α t i≠0 := by
    have H:=mul_pos (wp t) A
    grind only
  have Q := AwgnFieldToolkit.div_mul_cancel (a:=q) n0
  have W := AwgnFieldToolkit.div_mul_cancel (a:=q) (show w t≠0 by have H:=wp t;grind only)
  have Eq : x t i*α t i=q/w t := by
    change (q/(w t*α t i))*α t i=q/w t
    have E : ((q/(w t*α t i))*α t i-q/w t)*w t=0 := by grind only
    have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show w t≠0 by have H:=wp t;grind only)
    have T := congrArg (fun z:R=>z*(1/w t)) E
    grind only
  have last : simplexCenteredAdjust (α t) (I t) (h t) (w t) (r t) i=α t i*(r t+x t i) := by
    change r t*α t i+q/w t=_
    rw [←Eq]
    grind only
  rw [last]
  grind only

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
