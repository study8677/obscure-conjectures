import AWGNPlanarOppositePair

namespace AwgnCompletion.PlanarAux
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_nonneg mul_pos mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

def perp (r a : Point) : R := r.x*a.y-r.y*a.x

theorem score_comm (a b : Point) : score a b=score b a := by unfold score; grind

theorem perpendicular_identity (r a b : Point) :
    perp r a*perp r b+score r a*score r b=score r r*score a b := by
  unfold perp score
  grind

theorem square_nonnegative (x : R) : 0≤x*x := by
  by_cases h : 0≤x
  · exact mul_nonneg h h
  · have H := mul_nonneg (show 0≤-x by grind) (show 0≤-x by grind)
    grind

theorem score_self_nonneg (r : Point) : 0≤score r r := by
  unfold score
  have Hx := square_nonnegative r.x
  have Hy := square_nonnegative r.y
  grind

theorem choose_smaller_square (a b : R) (h : 0<a*b) :
    ∃ p : R, (p=a ∨ p=b) ∧ p*p≤a*b := by
  by_cases ha : 0≤a
  · have hb : 0≤b := by
      by_cases H : 0≤b
      · exact H
      · have P := mul_nonneg ha (show 0≤-b by grind)
        grind
    by_cases l : a≤b
    · exact ⟨a,Or.inl rfl,mul_le_mul_of_nonneg_left l ha⟩
    · have P := mul_le_mul_of_nonneg_right (show b≤a by grind) hb
      exact ⟨b,Or.inr rfl,P⟩
  · have hb : 0≤-b := by
      by_cases H : 0≤-b
      · exact H
      · have P := mul_nonneg (show 0≤-a by grind) (show 0≤b by grind)
        grind
    by_cases l : -a≤-b
    · have P := mul_le_mul_of_nonneg_left l (show 0≤-a by grind)
      exact ⟨a,Or.inl rfl,by grind⟩
    · have P := mul_le_mul_of_nonneg_right (show -b≤-a by grind) hb
      exact ⟨b,Or.inr rfl,by grind⟩

theorem cross_perp_negative (r a b : Point)
    (ha : score r a<0) (hb : score r b<0) (hab : score a b<0) :
    perp r a*perp r b<0 := by
  have I := perpendicular_identity r a b
  have J := score_self_nonneg r
  have K := mul_nonneg J (show 0≤-(score a b) by grind)
  have H := mul_pos (show 0< -(score r a) by grind) (show 0< -(score r b) by grind)
  grind

theorem opposite_product_same_sign (a b q : R) (ha : a*q<0) (hb : b*q<0) :
    0<a*b := by
  by_cases hq : 0≤q
  · have x : a<0 := by
      by_cases h : a<0
      · exact h
      · have H := mul_nonneg (show 0≤a by grind) hq
        grind
    have y : b<0 := by
      by_cases h : b<0
      · exact h
      · have H := mul_nonneg (show 0≤b by grind) hq
        grind
    have P := mul_pos (show 0< -a by grind) (show 0< -b by grind)
    grind
  · have x : 0<a := by
      by_cases h : 0<a
      · exact h
      · have H := mul_nonneg (show 0≤-a by grind) (show 0≤-q by grind)
        grind
    have y : 0<b := by
      by_cases h : 0<b
      · exact h
      · have H := mul_nonneg (show 0≤-b by grind) (show 0≤-q by grind)
        grind
    exact mul_pos x y

theorem five_points_disjoint_pairs_geometry (r a₁ a₂ b₁ b₂ : Point)
    (har : ∀ a, (a=a₁ ∨ a=a₂) → score r a<0)
    (hbr : ∀ b, (b=b₁ ∨ b=b₂) → score r b<0)
    (hab : ∀ a b, (a=a₁ ∨ a=a₂) → (b=b₁ ∨ b=b₂) → score a b<0) :
    ∃ a b, (a=a₁ ∨ a=a₂) ∧ (b=b₁ ∨ b=b₂) ∧
      0≤score a₁ a₂+score b₁ b₂+2*score a b := by
  have hA := opposite_product_same_sign _ _ _
    (cross_perp_negative r a₁ b₁ (har _ (Or.inl rfl)) (hbr _ (Or.inl rfl)) (hab _ _ (Or.inl rfl) (Or.inl rfl)))
    (cross_perp_negative r a₂ b₁ (har _ (Or.inr rfl)) (hbr _ (Or.inl rfl)) (hab _ _ (Or.inr rfl) (Or.inl rfl)))
  have B₁ := cross_perp_negative r a₁ b₁ (har _ (Or.inl rfl)) (hbr _ (Or.inl rfl)) (hab _ _ (Or.inl rfl) (Or.inl rfl))
  have B₂ := cross_perp_negative r a₁ b₂ (har _ (Or.inl rfl)) (hbr _ (Or.inr rfl)) (hab _ _ (Or.inl rfl) (Or.inr rfl))
  rw [AwgnFieldToolkit.mul_comm] at B₁ B₂
  have hB := opposite_product_same_sign _ _ _ B₁ B₂
  obtain ⟨x,hx,hx'⟩ := choose_smaller_square _ _ hA
  obtain ⟨y,hy,hy'⟩ := choose_smaller_square _ _ hB
  have X : ∃ a, (a=a₁ ∨ a=a₂) ∧ perp r a=x := by
    rcases hx with h|h
    · exact ⟨a₁,Or.inl rfl,h.symm⟩
    · exact ⟨a₂,Or.inr rfl,h.symm⟩
  have Y : ∃ b, (b=b₁ ∨ b=b₂) ∧ perp r b=y := by
    rcases hy with h|h
    · exact ⟨b₁,Or.inl rfl,h.symm⟩
    · exact ⟨b₂,Or.inr rfl,h.symm⟩
  obtain ⟨a,ha,ex⟩ := X
  obtain ⟨b,hb,ey⟩ := Y
  refine ⟨a,b,ha,hb,?_⟩
  have I := perpendicular_identity r a₁ a₂
  have J := perpendicular_identity r b₁ b₂
  have K := perpendicular_identity r a b
  rw [ex,ey] at K
  have P := square_nonnegative (x+y)
  have P₁ := mul_pos (show 0< -(score r a₁) by have h:=har a₁ (Or.inl rfl);grind)
                     (show 0< -(score r a₂) by have h:=har a₂ (Or.inr rfl);grind)
  have P₂ := mul_pos (show 0< -(score r b₁) by have h:=hbr b₁ (Or.inl rfl);grind)
                     (show 0< -(score r b₂) by have h:=hbr b₂ (Or.inr rfl);grind)
  have P₃ := mul_pos (show 0< -(score r a) by have h:=har a ha;grind)
                     (show 0< -(score r b) by have h:=hbr b hb;grind)
  have D : 0<score r r := by
    have d := score_self_nonneg r
    by_cases h : 0<score r r
    · exact h
    · have z : score r r=0 := by grind
      have H := har a₁ (Or.inl rfl)
      unfold score at z H
      have px := square_nonnegative r.x
      have py := square_nonnegative r.y
      grind
  by_cases Q : 0≤score a₁ a₂+score b₁ b₂+2*score a b
  · exact Q
  · have c := mul_pos D (show 0< -(score a₁ a₂+score b₁ b₂+2*score a b) by grind)
    grind

end AwgnCompletion.PlanarAux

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
