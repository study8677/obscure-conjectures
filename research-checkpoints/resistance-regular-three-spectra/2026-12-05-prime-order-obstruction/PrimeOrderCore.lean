import Lean

namespace PrimeResistanceCore

theorem complement_product_identity (n d e j : Int)
    (h : d + e + 1 = n + j) :
    (n - 1 - d) * (n - 1 - e) = d * e - (n - 1) * j := by
  have he : e = n + j - d - 1 := by omega
  rw [he]
  grind

theorem obstruction_identity (n x y j : Int) (h : x + y + j + 1 = n) :
    (n - 3) * (2 * x * (n - x) - n * j) - 2 * n * x * y =
      -(2 * x * (2 * n - 3 * x)) - n * j * (n - 2 * x - 3) := by
  have hy : y = n - x - j - 1 := by omega
  rw [hy]
  grind

theorem conjugate_case_impossible (n x y j r k : Int)
    (hn : 5 ≤ n) (hx : 0 < x) (hxy : x < y) (hj : 1 ≤ j)
    (hs : x + y + j + 1 = n)
    (hr : 0 < r) (hrBound : 2 * r ≤ n - 3)
    (hcap : n * k < x * (n - x))
    (hxyProduct : x * y = r * (2 * k - j)) : False := by
  have hgap : 0 ≤ n - 2 * x - 3 := by omega
  have hv : 0 < 2 * n - 3 * x := by omega
  have hp : 0 < 2 * x * (2 * n - 3 * x) :=
    Int.mul_pos (by omega) hv
  have hq : 0 ≤ n * j * (n - 2 * x - 3) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hgap
  have hbelow : (n - 3) * (2 * x * (n - x) - n * j) < 2 * n * x * y := by
    have hId := obstruction_identity n x y j hs
    omega
  have hnonneg : 0 ≤ 2 * k - j := by
    by_cases hm : 2 * k - j < 0
    · have hbad := Int.mul_neg_of_pos_of_neg hr hm
      have hpos := Int.mul_pos hx (by omega : 0 < y)
      omega
    · omega
  have hA : 2 * n * k - n * j < 2 * x * (n - x) - n * j := by
    have hid : 2 * n * k = 2 * (n * k) := by grind
    have hid2 : 2 * x * (n - x) = 2 * (x * (n - x)) := by grind
    omega
  have hscaled := Int.mul_lt_mul_of_pos_left hA (by omega : 0 < n - 3)
  have hbound := Int.mul_le_mul_of_nonneg_right hrBound hnonneg
  have hbound' := Int.mul_le_mul_of_nonneg_left hbound (by omega : 0 ≤ n)
  have hleft : n * (2 * r * (2 * k - j)) = 2 * n * x * y := by
    calc
      n * (2 * r * (2 * k - j)) = 2 * n * (r * (2 * k - j)) := by grind
      _ = 2 * n * (x * y) := by rw [← hxyProduct]
      _ = 2 * n * x * y := by grind
  have hright : n * ((n - 3) * (2 * k - j)) = (n - 3) * (2 * n * k - n * j) := by grind
  rw [hleft, hright] at hbound'
  omega

theorem single_positive_multiple (n t : Int)
    (hn : 0 < n) (ht : 0 < t) (hupper : t < 2 * n)
    (hdvd : n ∣ t) : t = n := by
  obtain ⟨q,hq⟩ := hdvd
  have h1 : 1 ≤ q := by
    by_cases neg : q ≤ 0
    · have h := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ n) neg
      omega
    · omega
  have h2 : q < 2 := by
    by_cases big : 2 ≤ q
    · have h := Int.mul_le_mul_of_nonneg_left big (by omega : 0 ≤ n)
      have id : n * 2 = 2 * n := by grind
      omega
    · omega
  have one : q = 1 := by omega
  simp [hq, one]

theorem not_divisible_below (n t : Int) (ht : 0 < t) (h : t < n) :
    ¬ n ∣ t := by
  intro hd
  have eq := single_positive_multiple n t (by omega) ht (by omega) hd
  omega

theorem pair_sum_is_order (n j A B u r d e : Int)
    (primeDvd : ∀ a b : Int, n ∣ a * b → n ∣ a ∨ n ∣ b)
    (hj : 0 < j) (hj' : j < n) (hA : 0 < A) (hA' : A < 2 * n)
    (hu : 1 ≤ u) (hr : 1 ≤ r) (hm : u + 2 * r = n - 1)
    (hQ : n ∣ j * B)
    (htrace : n * d * e = (u + r) * j * A + 2 * r * B) :
    A = n := by
  have hnj := not_divisible_below n j hj hj'
  have hnur := not_divisible_below n (u+r) (by omega) (by omega)
  obtain ⟨k,hk⟩ := (primeDvd j B hQ).resolve_left hnj
  have hmul : n ∣ (u + r) * j * A := by
    refine ⟨d * e - 2 * r * k, ?_⟩
    rw [hk] at htrace
    calc
      (u + r) * j * A = n * d * e - 2 * r * (n * k) := by omega
      _ = n * (d * e - 2 * r * k) := by grind
  have hnuj : ¬ n ∣ (u + r) * j := by
    intro h
    exact (primeDvd (u+r) j h).elim hnur hnj
  exact single_positive_multiple n A (by omega) hA hA'
    ((primeDvd ((u+r)*j) A hmul).resolve_left hnuj)

end PrimeResistanceCore

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let locals := env.constants.foldStage2
    (fun ns name _ => if env.isImportedConst name then ns else ns.push name) (#[] : Array Name)
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in locals do
    for a in (← collectAxioms n) do
      unless allowed.contains a do
        throwError "Nonstandard proof assumption {a} in {n}"
  logInfo m!"Recursively audited {locals.size} local declarations."
