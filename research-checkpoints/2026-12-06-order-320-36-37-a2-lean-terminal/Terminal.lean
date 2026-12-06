import Std

namespace RankFiveSimplex

def pos (x : Int) : Int := if x > 0 then x else 0
def neg (x : Int) : Int := if x < 0 then -x else 0

theorem split_value (x : Int) : x = pos x - neg x := by
  unfold pos neg
  split <;> split <;> omega

theorem point_bound (x : Int) (lo : -4 ≤ x) (hi : x ≤ 16) :
    x*x ≤ 16 * pos x + 4 * neg x := by
  unfold pos neg
  split <;> split
  · omega
  · have h := Int.mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ 16 - x by omega)
    rw [Int.mul_sub, Int.mul_comm x 16] at h
    omega
  · have h := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ 4 + x by omega)
    rw [Int.mul_add, Int.neg_mul, Int.neg_mul, Int.mul_comm x 4] at h
    omega
  · have h : x = 0 := by omega
    subst x
    decide

theorem strict_pos (x : Int) (lo : 0 < x) (hi : x < 16) :
    x*x < 16 * pos x + 4 * neg x := by
  have h := Int.mul_pos lo (show 0 < 16 - x by omega)
  rw [Int.mul_sub, Int.mul_comm x 16] at h
  unfold pos neg
  split <;> split <;> omega

theorem total_pos_bound
    (a b c d e f : Int)
    (ha : -4 ≤ a ∧ a ≤ 16) (hb : -4 ≤ b ∧ b ≤ 16)
    (hc : -4 ≤ c ∧ c ≤ 16) (hd : -4 ≤ d ∧ d ≤ 16)
    (he : -4 ≤ e ∧ e ≤ 16) (hf : -4 ≤ f ∧ f ≤ 16)
    (hz : a+b+c+d+e+f=0) :
    pos a + pos b + pos c + pos d + pos e + pos f ≤ 16 := by
  unfold pos
  repeat' split
  all_goals omega

theorem squared_bound
    (a b c d e f : Int)
    (ha : -4 ≤ a ∧ a ≤ 16) (hb : -4 ≤ b ∧ b ≤ 16)
    (hc : -4 ≤ c ∧ c ≤ 16) (hd : -4 ≤ d ∧ d ≤ 16)
    (he : -4 ≤ e ∧ e ≤ 16) (hf : -4 ≤ f ∧ f ≤ 16)
    (hz : a+b+c+d+e+f=0) :
    a*a+b*b+c*c+d*d+e*e+f*f ≤ 320 := by
  have ht := total_pos_bound a b c d e f ha hb hc hd he hf hz
  have A := point_bound a ha.1 ha.2
  have B := point_bound b hb.1 hb.2
  have C := point_bound c hc.1 hc.2
  have D := point_bound d hd.1 hd.2
  have E := point_bound e he.1 he.2
  have F := point_bound f hf.1 hf.2
  have az := split_value a
  have bz := split_value b
  have cz := split_value c
  have dz := split_value d
  have ez := split_value e
  have fz := split_value f
  omega


theorem saturation_forces_sixteen
    (a b c d e f : Int)
    (ha : -4 ≤ a ∧ a ≤ 16) (hb : -4 ≤ b ∧ b ≤ 16)
    (hc : -4 ≤ c ∧ c ≤ 16) (hd : -4 ≤ d ∧ d ≤ 16)
    (he : -4 ≤ e ∧ e ≤ 16) (hf : -4 ≤ f ∧ f ≤ 16)
    (hz : a+b+c+d+e+f=0)
    (hs : 320 ≤ a*a+b*b+c*c+d*d+e*e+f*f) :
    a = 16 ∨ b = 16 ∨ c = 16 ∨ d = 16 ∨ e = 16 ∨ f = 16 := by
  apply Classical.byContradiction
  intro hn
  have hna : a ≠ 16 := fun h => hn (Or.inl h)
  have hnb : b ≠ 16 := fun h => hn (Or.inr (Or.inl h))
  have hnc : c ≠ 16 := fun h => hn (Or.inr (Or.inr (Or.inl h)))
  have hnd : d ≠ 16 := fun h => hn (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hne : e ≠ 16 := fun h => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hnf : f ≠ 16 := fun h => hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have ht := total_pos_bound a b c d e f ha hb hc hd he hf hz
  have sq₁ := point_bound a ha.1 ha.2
  have sq₂ := point_bound b hb.1 hb.2
  have sq₃ := point_bound c hc.1 hc.2
  have sq₄ := point_bound d hd.1 hd.2
  have sq₅ := point_bound e he.1 he.2
  have sq₆ := point_bound f hf.1 hf.2
  have az := split_value a
  have bz := split_value b
  have cz := split_value c
  have dz := split_value d
  have ez := split_value e
  have fz := split_value f
  have ap : ¬0 < a := fun h => by have := strict_pos a h (by omega); omega
  have bp : ¬0 < b := fun h => by have := strict_pos b h (by omega); omega
  have cp : ¬0 < c := fun h => by have := strict_pos c h (by omega); omega
  have dp : ¬0 < d := fun h => by have := strict_pos d h (by omega); omega
  have ep : ¬0 < e := fun h => by have := strict_pos e h (by omega); omega
  have fp : ¬0 < f := fun h => by have := strict_pos f h (by omega); omega
  have hz' : pos a + pos b + pos c + pos d + pos e + pos f = 0 := by
    simp [pos, ap, bp, cp, dp, ep, fp]
  omega

theorem term_bound (a k : Int) (ha : -4 ≤ a) (hk : 0 ≤ k) :
    -4*k ≤ k*a := by
  have h := Int.mul_nonneg hk (show 0 ≤ a + 4 by omega)
  rw [Int.mul_add, Int.mul_comm k 4] at h
  omega

theorem no_terminal
    (a b c d e f : Int)
    (ha : -4 ≤ a ∧ a ≤ 16) (hb : -4 ≤ b ∧ b ≤ 16)
    (hc : -4 ≤ c ∧ c ≤ 16) (hd : -4 ≤ d ∧ d ≤ 16)
    (he : -4 ≤ e ∧ e ≤ 16) (hf : -4 ≤ f ∧ f ≤ 16)
    (hz : a+b+c+d+e+f=0)
    (hs : 320 ≤ a*a+b*b+c*c+d*d+e*e+f*f)
    (row : ∀ v : Int, (v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e ∨ v = f) →
      ∃ k₁ k₂ k₃ k₄ k₅ k₆ : Int,
        0 ≤ k₁ ∧ 0 ≤ k₂ ∧ 0 ≤ k₃ ∧ 0 ≤ k₄ ∧ 0 ≤ k₅ ∧ 0 ≤ k₆ ∧
        k₁+k₂+k₃+k₄+k₅+k₆ = 2 ∧
        k₁*a+k₂*b+k₃*c+k₄*d+k₅*e+k₆*f = -2*v) : False := by
  have h := saturation_forces_sixteen a b c d e f ha hb hc hd he hf hz hs
  have h' : 16 = a ∨ 16 = b ∨ 16 = c ∨ 16 = d ∨ 16 = e ∨ 16 = f := by
    simpa only [eq_comm] using h
  obtain ⟨k₁,k₂,k₃,k₄,k₅,k₆,h₁,h₂,h₃,h₄,h₅,h₆,hk,hr⟩ := row 16 h'
  have A := term_bound a k₁ ha.1 h₁
  have B := term_bound b k₂ hb.1 h₂
  have C := term_bound c k₃ hc.1 h₃
  have D := term_bound d k₄ hd.1 h₄
  have E := term_bound e k₅ he.1 h₅
  have F := term_bound f k₆ hf.1 h₆
  omega

#print axioms RankFiveSimplex.squared_bound
#print axioms RankFiveSimplex.no_terminal
end RankFiveSimplex
