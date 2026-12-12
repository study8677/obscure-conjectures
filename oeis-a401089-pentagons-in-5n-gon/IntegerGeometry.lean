import Std

namespace A401089.IntGeometry

def fits (t N e f : Int) : Prop :=
  e - f ≤ t ∧ f - e ≤ t ∧ t ≤ e + f ∧ e + f ≤ N - t

theorem arc_test_iff (t N e f : Int) :
    (-e ≤ t - f ∧ t - f ≤ e ∧ e ≤ t + f ∧ t + f ≤ N - e) ↔
      fits t N e f := by
  unfold fits
  omega

theorem near_arc (N t e f : Int) (ht : 0 < t) (hf : 0 < f)
    (htN : 2 * t < N) (hfN : 2 * f < N)
    (h : t + f ≤ e ∨ N - e ≤ t + f) :
    -e < t - f ∧ t - f < e := by
  omega

def phase4 (a u : Int) : Int := if u ≤ 4 * a then 4 * a - u else u - 4 * a
def phase6 (a u : Int) : Int := if u ≤ 6 * a then 6 * a - u else u - 6 * a
def phase8 (a u : Int) : Int := if u ≤ 8 * a then 2 * a + u else 18 * a - u

def templateFits (a u : Int) : Prop :=
  fits (4 * a) (20 * a) u (phase4 a u) ∧
  fits (4 * a) (20 * a) (phase4 a u) (phase6 a u) ∧
  fits (4 * a) (20 * a) (phase6 a u) (5 * a) ∧
  fits (4 * a) (20 * a) (5 * a) (phase8 a u) ∧
  fits (4 * a) (20 * a) (phase8 a u) u

theorem fitted_phase (a u : Int) (ha : 0 < a) (hl : 0 ≤ u)
    (hh : u ≤ 10 * a) :
    templateFits a u ↔ (a ≤ u ∧ u ≤ 3 * a) ∨ u = 7 * a := by
  by_cases h4 : u ≤ 4 * a <;> by_cases h6 : u ≤ 6 * a <;>
    by_cases h8 : u ≤ 8 * a <;>
    simp only [templateFits, fits, phase4, phase6, phase8, h4, h6, h8,
      ite_true, ite_false] <;> omega

theorem weight_sum (a : Int) :
    10 * (a / 2 + 1) - 5 - (if a % 2 = 0 then 5 else 0) = 5 * a := by
  by_cases h : a % 2 = 0 <;> simp only [h, ite_true, ite_false] <;> omega


/-- A lifted description of the endpoint alternation test for adjacent chords.
The proof does not identify abstract cyclic order with geometric intersection. -/
def alternatingClosed (t N e f : Int) : Prop :=
  ((-e ≤ t-f ∧ t-f ≤ e) ∧ (e ≤ t+f ∧ t+f ≤ N-e)) ∨
  ((t-f ≤ -e ∨ e ≤ t-f) ∧ (t+f ≤ e ∨ N-e ≤ t+f))

theorem alternating_closed_iff (N t e f : Int) (ht : 0 < t)
    (hf : 0 < f) (htN : 2 * t < N) (hfN : 2 * f < N) :
    alternatingClosed t N e f ↔ fits t N e f := by
  unfold alternatingClosed
  rw [← arc_test_iff]
  constructor
  · intro h
    rcases h with h | ⟨hA,hB⟩
    · exact ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩
    · have hI := near_arc N t e f ht hf htN hfN hB
      omega
  · intro h
    exact Or.inl ⟨⟨h.1,h.2.1⟩,⟨h.2.2.1,h.2.2.2⟩⟩

theorem positive_interval_offsets (a u : Int) (ha : 0 < a)
    (hl : a ≤ u) (hh : u ≤ 3 * a) :
    0 < u ∧ u < 5*a ∧
    0 < phase4 a u ∧ phase4 a u ≤ 5*a ∧
    0 < phase6 a u ∧ phase6 a u ≤ 5*a ∧
    0 < phase8 a u ∧ phase8 a u ≤ 5*a := by
  have h4 : u ≤ 4*a := by omega
  have h6 : u ≤ 6*a := by omega
  have h8 : u ≤ 8*a := by omega
  simp only [phase4, phase6, phase8, h4, h6, h8, ite_true]
  omega

theorem reflection_swaps_components (a u : Int) (hl : a ≤ u)
    (hh : u ≤ 3 * a) :
    phase4 a u = 4*a-u ∧
    phase4 a (4*a-u) = u ∧
    phase6 a (4*a-u) = phase8 a u ∧
    phase8 a (4*a-u) = phase6 a u := by
  have h4 : u ≤ 4*a := by omega
  have h6 : u ≤ 6*a := by omega
  have h8 : u ≤ 8*a := by omega
  have h4b : 4*a-u ≤ 4*a := by omega
  have h6b : 4*a-u ≤ 6*a := by omega
  have h8b : 4*a-u ≤ 8*a := by omega
  simp only [phase4, phase6, phase8, h4, h6, h8, h4b, h6b, h8b, ite_true, true_and]
  omega

theorem unique_min_arithmetic (a u : Int)
    (hl : a ≤ u) (hh : u < 2*a) :
    u < 4*a-u ∧ u < 6*a-u ∧ u < 5*a ∧ u < 2*a+u ∧
    (4*a-u = 2*a+u ↔ u = a) := by
  omega

theorem endpoint_max_arithmetic (a : Int) (ha : 0 < a) :
    2*a < 5*a ∧ 4*a < 5*a := by
  omega


/-- Homogeneous determinant numerator for the rational circle chart.
The factor 1+u² is from the common denominator at the base point. -/
theorem circle_determinant_num (u v w : Int) :
    (((1-v^2)*(1+u^2) - (1-u^2)*(1+v^2)) *
        ((2*w)*(1+u^2) - (2*u)*(1+w^2)) -
      ((2*v)*(1+u^2) - (2*u)*(1+v^2)) *
        ((1-w^2)*(1+u^2) - (1-u^2)*(1+w^2))) =
      4*(v-u)*(w-u)*(w-v)*(1+u^2) := by
  grind

end A401089.IntGeometry
