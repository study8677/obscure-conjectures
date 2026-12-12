import Std

namespace PrimitiveGram

/-- This is the entrywise inverse identity for the block qI-J of size q-1,
written with a finite list of arbitrary integer coefficients. -/
def transform (q : Int) (cs : List Int) : List Int :=
  cs.map (fun c => q*c - cs.sum)

theorem sum_linear (q s : Int) (cs : List Int) :
    (cs.map (fun c => q*c-s)).sum = q*cs.sum - (cs.length : Int)*s := by
  induction cs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Int.natCast_add,
      Int.natCast_one, Int.mul_add, Int.add_mul, Int.one_mul]
    omega

theorem sum_transform (q : Int) (cs : List Int)
    (hsize : q = (cs.length : Int)+1) : (transform q cs).sum = cs.sum := by
  rw [transform, sum_linear, hsize, Int.add_mul, Int.one_mul]
  omega

theorem left_inverse_coordinate (q : Int) (cs : List Int)
    (hsize : q = (cs.length : Int)+1) (c : Int) :
    q*c-cs.sum+(transform q cs).sum = q*c := by
  rw [sum_transform q cs hsize]
  omega

theorem sum_scaled (q : Int) (cs : List Int) :
    (cs.map (fun c => q*c)).sum = q*cs.sum := by
  simpa using sum_linear q 0 cs

theorem scaled_left_inverse_coordinate (lo q : Int) (cs : List Int)
    (hsize : q = (cs.length : Int)+1) (c : Int) :
    lo*(q*c-cs.sum)+((transform q cs).map (fun a => lo*a)).sum = (lo*q)*c := by
  rw [sum_scaled, ← Int.mul_add, left_inverse_coordinate q cs hsize, Int.mul_assoc]

theorem sum_zero_of_all_zero (cs : List Int) (h : ∀ x ∈ cs, x=0) : cs.sum=0 := by
  induction cs with
  | nil => rfl
  | cons a tl ih =>
    rw [List.sum_cons, h a (by simp), ih (fun x hx => h x (by simp [hx])), Int.zero_add]

theorem recover_zero (lo q : Int) (cs : List Int)
    (hsize : q = (cs.length : Int)+1) (hl : 0 < lo)
    (hzero : ∀ c ∈ cs, lo*(q*c-cs.sum) = 0) :
    ∀ c ∈ cs, c = 0 := by
  have hq : 0 < q := by omega
  have hs : ((transform q cs).map (fun a => lo*a)).sum = 0 := by
    apply sum_zero_of_all_zero
    simp only [transform, List.map_map, Function.comp_def, List.mem_map]
    rintro _ ⟨c, hc, rfl⟩
    exact hzero c hc
  intro c hc
  have h := scaled_left_inverse_coordinate lo q cs hsize c
  rw [hzero c hc, hs, Int.zero_add] at h
  have hn : lo*q ≠ 0 := Int.ne_of_gt (Int.mul_pos hl hq)
  exact (Int.mul_eq_zero.mp h.symm).resolve_left hn

/-- Unscaled left matrix I+J acts by adding the row sum to each coordinate. -/
def addRowSum (cs : List Int) : List Int :=
  cs.map (fun c => c+cs.sum)

/-- An exact integer recovery relation, with no division and no field axiom. -/
theorem left_inverse (lo q : Int) (cs : List Int)
    (hsize : q=(cs.length : Int)+1) :
    addRowSum ((transform q cs).map (fun a => lo*a)) =
      cs.map (fun c => (lo*q)*c) := by
  simp only [addRowSum, transform, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro c _
  simpa only [transform, List.map_map, Function.comp_def] using
    scaled_left_inverse_coordinate lo q cs hsize c

end PrimitiveGram
