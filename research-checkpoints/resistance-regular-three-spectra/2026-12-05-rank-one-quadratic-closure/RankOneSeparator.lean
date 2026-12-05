import Lean

namespace RankOneSeparator

theorem bottom_no_top (a b j m t : Int) (ha : 0 < a)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (strict : j*a < a+b)
    (h : 2*a*m+(a+b)*t=j*a) (hb : a < b) : t=0 := by
  have h1 : 0 ≤ 2*a*m := Int.mul_nonneg (by omega) hm
  by_cases hz : t=0
  · exact hz
  · have hp : 1 ≤ t := by omega
    have h2 := Int.mul_le_mul_of_nonneg_left hp (by omega : 0 ≤ a+b)
    rw [Int.mul_one] at h2
    omega

theorem middle_has_bottom (a b j m t : Int) (ha : 0 < a) (hb : a<b)
    (hj : 0<j) (hm : 0≤m) (ht : 0≤t) (h : 2*a*m-(b-a)*t=j*a) : 0<m := by
  have hn : 0≤(b-a)*t := Int.mul_nonneg (by omega) ht
  have hp : 0<j*a := Int.mul_pos hj ha
  by_cases x : m=0
  · rw [x,Int.mul_zero] at h
    omega
  · omega

theorem top_has_middle (a b j m : Int) (ha : 0<a) (hb : a<b) (hj : 0<j)
    (hm : 0≤m) (h : (b-a)*m=j*b) : 0<m := by
  have hp : 0<j*b := Int.mul_pos hj (by omega)
  by_cases x : m=0
  · rw [x,Int.mul_zero] at h
    omega
  · omega

theorem separator_no_graph {V : Type} (edge : V → V → Prop)
    (bottom middle top : V → Prop)
    (top_exists : ∃ v, top v)
    (top_middle : ∀ v, top v → ∃ w, middle w ∧ edge w v)
    (middle_bottom : ∀ w, middle w → ∃ u, bottom u ∧ edge w u)
    (no_common : ∀ u v w, bottom u → top v → edge w u → edge w v → False) :
    False := by
  obtain ⟨v,hv⟩ := top_exists
  obtain ⟨w,hw,hvw⟩ := top_middle v hv
  obtain ⟨u,hu,huw⟩ := middle_bottom w hw
  exact no_common u v w hu hv huw hvw

end RankOneSeparator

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
