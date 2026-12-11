import AWGNGeneralFourthPaperLimit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_nonneg mul_pos mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

/-- The suppressed coordinate of a non-singleton site can contribute a
negative product only if its opposite-sign factor is controlled by the
one-sided cap to the distinguished site. -/
theorem singleton_product_lower (s K δ a b : R) (hs : 0≤s) (hK : 0≤K) (hδ : 0≤δ)
    (ha : -δ≤a ∧ a≤δ) (hb : -δ≤b ∧ b≤δ)
    (A : s*a≤K) (B : s*b≤K) : -(K*δ)≤s*a*b := by
  have KD := mul_nonneg hK hδ
  by_cases ha0 : 0≤a
  · by_cases hb0 : 0≤b
    · have J := mul_nonneg (mul_nonneg hs ha0) hb0
      grind
    · have J := mul_le_mul_of_nonneg_right A (show 0≤-b by grind)
      have L := mul_le_mul_of_nonneg_left (show -b≤δ by grind) hK
      grind
  · by_cases hb0 : 0≤b
    · have J := mul_le_mul_of_nonneg_right B (show 0≤-a by grind)
      have L := mul_le_mul_of_nonneg_left (show -a≤δ by grind) hK
      grind
    · have J := mul_nonneg (mul_nonneg hs (show 0≤-a by grind)) (show 0≤-b by grind)
      grind

/-- If a unit vector has small first coordinate a, the norm u of its
tail is positive and close to one. -/
theorem singleton_tail_norm_close (δ a u : R) (hδ : 0≤δ) (hD : δ≤1/2)
    (ha : -δ≤a ∧ a≤δ) (hu : 0≤u) (Q : u*u=1-a*a) :
    0<u ∧ u≤1 ∧ 1-δ≤u := by
  have A : a*a≤δ*δ := by
    by_cases P : 0≤a
    · have I := mul_le_mul_of_nonneg_right ha.2 P
      have J := mul_le_mul_of_nonneg_left ha.2 hδ
      grind
    · have G : 0≤-a := by grind
      have E : -a≤δ := by grind
      have I := mul_le_mul_of_nonneg_right E G
      have J := mul_le_mul_of_nonneg_left E hδ
      grind
  have B := mul_le_mul_of_nonneg_right hD hδ
  have U : u≤1 := by
    by_cases h : u≤1
    · exact h
    · have G := mul_pos (show 0<u-1 by grind) (show 0<u+1 by grind)
      have A0 := PlanarAux.square_nonnegative a
      grind
  have C := mul_nonneg (show 0≤1-u by grind) hu
  have D : δ*δ≤δ := by grind
  have E : u*u≤u := by grind
  have F : 1-δ≤u*u := by grind
  exact ⟨by grind,U,by grind⟩


/-- Pointwise one-sided error after deleting and renormalizing a small
coordinate. q is the new scaled score, and x the old scaled score. -/
theorem singleton_normalized_score_upper (s K δ a b u v q x : R)
    (hs : 0≤s) (hK : 0≤K) (hδ : 0≤δ) (hD : δ≤1/4)
    (ha : -δ≤a ∧ a≤δ) (hb : -δ≤b ∧ b≤δ)
    (A : s*a≤K) (B : s*b≤K)
    (U : 0≤u) (V : 0≤v) (UU : u*u=1-a*a) (VV : v*v=1-b*b)
    (hx : x≤K) (E : x=q*(u*v)+s*a*b) : q≤x+7*K*δ := by
  have U' := singleton_tail_norm_close δ a u hδ (by grind) ha U UU
  have V' := singleton_tail_norm_close δ b v hδ (by grind) hb V VV
  have lo := singleton_product_lower s K δ a b hs hK hδ ha hb A B
  have Q0 := mul_le_mul_of_nonneg_right U'.2.2 V
  have Q1 := mul_le_mul_of_nonneg_left V'.2.2 (show 0≤1-δ by grind)
  have Q2 := mul_le_mul_of_nonneg_right U'.2.1 V
  have Q3 := mul_nonneg (show 0≤1-δ by grind) (show 0≤1-δ by grind)
  have lb : 1-2*δ≤u*v := by have Y := PlanarAux.square_nonnegative δ;grind
  have ub : u*v≤1 := by grind
  have half : (1:R)/2≤u*v := by grind
  have ds := mul_le_mul_of_nonneg_left hD hK
  by_cases hq : 0≤q
  · have P := mul_le_mul_of_nonneg_left half hq
    have qcap : q≤3*K := by grind
    have Err := mul_le_mul_of_nonneg_right qcap (show 0≤1-u*v by grind)
    have Err' := mul_le_mul_of_nonneg_left (show 1-u*v≤2*δ by grind) (show 0≤3*K by grind)
    grind
  · have Err := mul_nonneg (show 0≤-q by grind) (show 0≤1-u*v by grind)
    have kd := mul_nonneg hK hδ
    grind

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
