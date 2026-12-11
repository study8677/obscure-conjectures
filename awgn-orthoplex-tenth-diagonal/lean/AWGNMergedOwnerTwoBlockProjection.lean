import AWGNWeightedRowContraction
import AWGNPairPhysicalMatrix
import AWGNDualPhysicalBounds

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum CoordinateIndependent dot)
open AwgnFieldToolkit (mul_pos mul_nonneg le_of_lt mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel)

private theorem twoMulDiv (x a : R) (ap : 0<a) : (x/a)*a=x := div_mul_cancel (by grind only)

private theorem twoDivPos (x a : R) (xp : 0<x) (ap : 0<a) : 0<x/a := by
  have M := mul_pos xp (inverse_positive_of_positive _ ap)
  grind only

private theorem twoSame (ni nj ai aj M L P h c e : R)
    (ni0 : 0≤ni) (nj0 : 0≤nj) (ap : 0<ai) (bp : 0<aj) (Mp : 0<M)
    (h0 : 0≤h) (njL : nj≤L*aj) (Pa : ai*ni≤P)
    (eH : e≤h*ni*nj) (sm : h*P*L≤c) : e*(M/aj)≤c*(M/ai) := by
  have na : 0≤L := by
    by_cases H : 0≤L
    · exact H
    · have K := mul_pos (show 0< -L by grind only) bp
      grind only
  have ea := twoMulDiv M ai ap
  have eb := twoMulDiv M aj bp
  have pos := le_of_lt (twoDivPos M aj Mp bp)
  have C1 := mul_le_mul_of_nonneg_right eH pos
  have C2 := mul_le_mul_of_nonneg_left njL (mul_nonneg h0 ni0)
  have C3 := mul_le_mul_of_nonneg_right C2 pos
  have C4 := mul_le_mul_of_nonneg_right Pa (mul_nonneg h0 na)
  apply positive_scale_le_cancel ap
  calc
    _≤ai*((h*ni*nj)*(M/aj)) := mul_le_mul_of_nonneg_left C1 (le_of_lt ap)
    _≤ai*((h*ni*(L*aj))*(M/aj)) := mul_le_mul_of_nonneg_left C3 (le_of_lt ap)
    _=(h*(ai*ni)*L)*M := by grind only
    _≤(h*P*L)*M := by
      have H := mul_le_mul_of_nonneg_right C4 (le_of_lt Mp)
      grind only
    _≤c*M := mul_le_mul_of_nonneg_right sm (le_of_lt Mp)
    _=_ := by grind only

private theorem twoAcross (ai aj MA MB g c e : R) (ap : 0<ai) (bp : 0<aj) (MBp : 0<MB)
    (H : e*(ai*aj)≤g) (J : g*MB≤c*MA*(aj*aj)) :
    e*(MB/aj)≤c*(MA/ai) := by
  have ea := twoMulDiv MA ai ap
  have eb := twoMulDiv MB aj bp
  have H' := mul_le_mul_of_nonneg_right H (le_of_lt MBp)
  apply positive_scale_le_cancel (mul_pos ap (mul_pos bp bp))
  calc
    _=(e*(ai*aj))*MB := by grind only
    _≤g*MB := H'
    _≤c*MA*(aj*aj) := J
    _=_ := by grind only

set_option maxHeartbeats 2100000 in
/-- Restrict the first Gram solve to the two merged groups. No estimate
on third-owner profiles or comparisons with their scales enters. -/
theorem merged_owner_two_block_projection {n d : Nat}
    (W : Fin n→Fin d→R) (hi : CoordinateIndependent W) (P : Fin d→R)
    (isA : Fin n→Bool) (α N : Fin n→R)
    (MA MB LA LB PA PB h g c k : R)
    (αp : ∀ i,0<α i) (Np : ∀ i,0≤N i)
    (MAp : 0<MA) (MBp : 0<MB) (h0 : 0≤h)
    (cap : c*(n:R)≤1/2)
    (Nupper : ∀ i,N i≤(if isA i then LA else LB)*α i)
    (Nmean : ∀ i,α i*N i≤if isA i then PA else PB)
    (coarse : ∀ i j,realAbs (axisDefect W i j)≤h*N i*N j)
    (sharp : ∀ i j,isA i≠isA j→realAbs (axisDefect W i j)*(α i*α j)≤g)
    (sameA : h*PA*LA≤c) (sameB : h*PB*LB≤c)
    (acrossA : ∀ j,isA j=true→g*MA≤c*MB*(α j*α j))
    (acrossB : ∀ j,isA j=false→g*MB≤c*MA*(α j*α j))
    (rhs : ∀ i,realAbs (dot P (W i))≤k*((if isA i then MA else MB)/α i)) :
    ∀ i,realAbs (projectionCoefficients W hi P i)≤2*k*((if isA i then MA else MB)/α i) := by
  let ν := fun i=>(if isA i then MA else MB)/α i
  have pos i : 0<ν i := by
    cases q:isA i
    · simpa only [ν,q,Bool.false_eq_true,↓reduceIte] using twoDivPos MB (α i) MBp (αp i)
    · simpa only [ν,q,↓reduceIte] using twoDivPos MA (α i) MAp (αp i)
  have each i j : realAbs (axisDefect W i j)*ν j≤c*ν i := by
    cases ei:isA i <;> cases ej:isA j
    · have Nj := Nupper j
      have Ni := Nmean i
      simp only [ej,Bool.false_eq_true,↓reduceIte] at Nj
      simp only [ei,Bool.false_eq_true,↓reduceIte] at Ni
      simpa only [ν,ei,ej,Bool.false_eq_true,↓reduceIte] using
        twoSame (N i) (N j) (α i) (α j) MB LB PB h c _ (Np i) (Np j) (αp i) (αp j) MBp h0 Nj Ni (coarse i j) sameB
    · have D := sharp i j (by rw [ei,ej];decide)
      simpa only [ν,ei,ej,Bool.false_eq_true,↓reduceIte] using
        twoAcross (α i) (α j) MB MA g c _ (αp i) (αp j) MAp D (acrossA j ej)
    · have D := sharp i j (by rw [ei,ej];decide)
      simpa only [ν,ei,ej,Bool.false_eq_true,↓reduceIte] using
        twoAcross (α i) (α j) MA MB g c _ (αp i) (αp j) MBp D (acrossB j ej)
    · have Nj := Nupper j
      have Ni := Nmean i
      simp only [ej,↓reduceIte] at Nj
      simp only [ei,↓reduceIte] at Ni
      simpa only [ν,ei,ej,↓reduceIte] using
        twoSame (N i) (N j) (α i) (α j) MA LA PA h c _ (Np i) (Np j) (αp i) (αp j) MAp h0 Nj Ni (coarse i j) sameA
  have small i : finSum (fun j=>realAbs (axisDefect W i j)*ν j)≤(c*(n:R))*ν i := by
    have E := AwgnFieldProjection.finSum_le _ _ (each i)
    rw [finSum_const_real] at E
    grind only
  exact weighted_row_contraction_solve ν (fun i=>dot P (W i)) (projectionCoefficients W hi P)
    (axisDefect W) (c*(n:R)) k pos rhs cap small (projection_as_gram_solve W hi P)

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
