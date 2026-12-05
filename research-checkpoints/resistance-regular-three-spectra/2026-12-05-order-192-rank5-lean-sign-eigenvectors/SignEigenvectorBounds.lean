import Lean

namespace RankFiveSignEigenvectors

theorem sumLeCountOne (xs : List Int) (h : ∀ x ∈ xs, x ≤ 1) :
    xs.sum ≤ (xs.count 1 : Int) := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have hx : x ≤ 1 := h x (by simp)
    have ht : ∀ y ∈ tail, y ≤ 1 := by
      intro y hy
      exact h y (by simp [hy])
    have hr := ih ht
    by_cases one : x = 1
    · subst x
      simp only [List.sum_cons, List.count_cons_self]
      omega
    · rw [List.sum_cons, List.count_cons_of_ne one]
      omega

theorem sumLeLengthAddCountTwo (xs : List Int) (h : ∀ x ∈ xs, x ≤ 2) :
    xs.sum ≤ (xs.length : Int) + (xs.count 2 : Int) := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have hx : x ≤ 2 := h x (by simp)
    have ht : ∀ y ∈ tail, y ≤ 2 := by
      intro y hy
      exact h y (by simp [hy])
    have hr := ih ht
    by_cases two : x = 2
    · subst x
      simp only [List.sum_cons, List.length_cons, List.count_cons_self]
      omega
    · rw [List.sum_cons, List.count_cons_of_ne two]
      simp only [List.length_cons]
      omega

theorem countMinusTwoDeficit (xs : List Int) (h : ∀ x ∈ xs, x ≤ 2) :
    4 * (xs.count (-2) : Int) ≤ 2 * (xs.length : Int) - xs.sum := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have hx : x ≤ 2 := h x (by simp)
    have ht : ∀ y ∈ tail, y ≤ 2 := by
      intro y hy
      exact h y (by simp [hy])
    have hr := ih ht
    by_cases minusTwo : x = -2
    · subst x
      simp only [List.sum_cons, List.length_cons, List.count_cons_self]
      omega
    · rw [List.sum_cons, List.count_cons_of_ne minusTwo]
      simp only [List.length_cons]
      omega

theorem capOppositeAtPlateau (xs : List Int)
    (h : ∀ x ∈ xs, x ≤ 2)
    (hdeg : xs.length = 21) (hsum : xs.sum = 34) :
    xs.count (-2) ≤ 2 := by
  have hc := countMinusTwoDeficit xs h
  omega

theorem countValuesAsFilter
    (xs : List Nat) (f : Nat → Int) (c : Int) :
    (xs.map f).count c = (xs.filter (fun x => f x == c)).length := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    by_cases hx : f x = c
    · simp [hx, ih]
    · simp [hx, ih]

theorem positiveClassBound
    (vertices : List Nat) (f : Nat → Int) (adj : Nat → Bool) (v : Nat)
    (hmem : v ∈ vertices) (hv : f v = 1) (hself : adj v = false)
    (hub : ∀ x ∈ vertices, f x ≤ 1)
    (hd : 4 ≤ (vertices.filter adj).length)
    (heig : ((vertices.filter adj).map f).sum =
      ((vertices.filter adj).length : Int) - 4) :
    (vertices.filter adj).length - 3 ≤ (vertices.filter (fun x => f x == 1)).length := by
  let A := vertices.filter adj
  let S := vertices.filter (fun x => f x == 1)
  have H : ∀ x ∈ A.map f, x ≤ 1 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
    exact hub u (List.mem_filter.mp hu).1
  have hmax := sumLeCountOne (A.map f) H
  rw [countValuesAsFilter] at hmax
  have hswap : A.filter (fun x => f x == 1) = S.filter adj := by
    simp only [A, S, List.filter_filter, Bool.and_comm]
  rw [hswap] at hmax
  have hvS : v ∈ S := by
    simp [S, hmem, hv]
  have hle := List.length_filter_le adj S
  have hneq : (S.filter adj).length ≠ S.length := by
    intro h
    have allAdj := List.length_filter_eq_length_iff.mp h
    have hadj := allAdj v hvS
    simp [hself] at hadj
  change 4 ≤ A.length at hd
  change (A.map f).sum = (A.length : Int) - 4 at heig
  change A.length - 3 ≤ S.length
  omega

theorem filterAllRetained
    (vertices : List Nat) (a b : Nat → Bool)
    (h : ∀ x ∈ vertices, b x → a x) :
    (vertices.filter a).filter b = vertices.filter b := by
  induction vertices with
  | nil => simp
  | cons x tail ih =>
    have ht : ∀ y ∈ tail, b y → a y := by
      intro y hy hyb
      exact h y (by simp [hy]) hyb
    have hr := ih ht
    by_cases hbx : b x
    · have hax := h x (by simp) hbx
      simp [hbx, hax, hr]
    · by_cases hax : a x
      · simp [hbx, hax, hr]
      · simp [hbx, hax, hr]

theorem positiveExtremeClassBound
    (vertices : List Nat) (f : Nat → Int) (adj : Nat → Bool) (v : Nat)
    (hmem : v ∈ vertices) (hv : f v = 2) (hself : adj v = false)
    (hub : ∀ x ∈ vertices, f x ≤ 2)
    (hd : 8 ≤ (vertices.filter adj).length)
    (heig : ((vertices.filter adj).map f).sum =
      2 * (((vertices.filter adj).length : Int) - 4)) :
    (vertices.filter adj).length - 7 ≤ (vertices.filter (fun x => f x == 2)).length := by
  let A := vertices.filter adj
  let S := vertices.filter (fun x => f x == 2)
  have H : ∀ x ∈ A.map f, x ≤ 2 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
    exact hub u (List.mem_filter.mp hu).1
  have hmax := sumLeLengthAddCountTwo (A.map f) H
  rw [List.length_map, countValuesAsFilter] at hmax
  have hswap : A.filter (fun x => f x == 2) = S.filter adj := by
    simp only [A, S, List.filter_filter, Bool.and_comm]
  rw [hswap] at hmax
  have hvS : v ∈ S := by
    simp [S, hmem, hv]
  have hle := List.length_filter_le adj S
  have hneq : (S.filter adj).length ≠ S.length := by
    intro h
    have allAdj := List.length_filter_eq_length_iff.mp h
    have hadj := allAdj v hvS
    simp [hself] at hadj
  change 8 ≤ A.length at hd
  change (A.map f).sum = 2 * ((A.length : Int) - 4) at heig
  change A.length - 7 ≤ S.length
  omega

theorem allOppositeNeighborsAtMostTwo
    (vertices : List Nat) (f : Nat → Int) (adj : Nat → Bool)
    (h : ∀ x ∈ vertices, f x ≤ 2)
    (hOpp : ∀ x ∈ vertices, f x = -2 → adj x)
    (hdeg : (vertices.filter adj).length = 21)
    (hsum : ((vertices.filter adj).map f).sum = 34) :
    (vertices.filter (fun x => f x == -2)).length ≤ 2 := by
  have hN : ∀ x ∈ (vertices.filter adj).map f, x ≤ 2 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
    exact h v (List.mem_filter.mp hv).1
  have hb := capOppositeAtPlateau ((vertices.filter adj).map f) hN
    (by simpa only [List.length_map] using hdeg) hsum
  rw [countValuesAsFilter] at hb
  have hf := filterAllRetained vertices adj (fun x => f x == -2) (by
    intro x hx hf
    exact hOpp x hx (by simpa using hf))
  rw [hf] at hb
  exact hb

theorem negatedLabelSum (xs : List Nat) (f : Nat → Int) :
    (xs.map (fun x => -f x)).sum = -(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem inconsistentOppositeExtreme
    (vertices : List Nat) (f : Nat → Int) (plateauAdj oppAdj : Nat → Bool) (v : Nat)
    (hlo : ∀ x ∈ vertices, -2 ≤ f x)
    (hhi : ∀ x ∈ vertices, f x ≤ 2)
    (hop : ∀ x ∈ vertices, f x = -2 → plateauAdj x)
    (hdeg : (vertices.filter plateauAdj).length = 21)
    (hsum : ((vertices.filter plateauAdj).map f).sum = 34)
    (hv : v ∈ vertices) (hval : f v = -2) (hself : oppAdj v = false)
    (hdv : 21 ≤ (vertices.filter oppAdj).length)
    (heig : ((vertices.filter oppAdj).map f).sum =
      -(2 * (((vertices.filter oppAdj).length : Int) - 4))) :
    False := by
  have hsmall := allOppositeNeighborsAtMostTwo vertices f plateauAdj hhi hop hdeg hsum
  have hbig := positiveExtremeClassBound vertices (fun x => -f x) oppAdj v hv
    (by omega) hself
    (by
      intro x hx
      have hh := hlo x hx
      omega)
    (by omega)
    (by rw [negatedLabelSum, heig]; omega)
  have hf : (fun x => (-f x) == (2 : Int)) = (fun x => f x == (-2 : Int)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    omega
  rw [hf] at hbig
  omega

theorem forcedAdjOfNegFour
    (common correction : Nat) (edge : Bool)
    (h : (common : Int) - 2 - (if edge then (correction : Int) else 0) = -4) :
    edge = true := by
  cases edge
  · simp only [Bool.false_eq_true, ite_false, Int.sub_zero] at h
    omega
  · rfl

theorem inconsistentOppositeFromGramRow
    (vertices : List Nat) (f : Nat → Int)
    (plateauAdj oppAdj : Nat → Bool) (common correction : Nat → Nat) (v : Nat)
    (hlo : ∀ x ∈ vertices, -2 ≤ f x)
    (hhi : ∀ x ∈ vertices, f x ≤ 2)
    (hrow : ∀ x ∈ vertices, f x = -2 →
      (common x : Int) - 2 - (if plateauAdj x then (correction x : Int) else 0) = 2 * f x)
    (hdeg : (vertices.filter plateauAdj).length = 21)
    (hsum : ((vertices.filter plateauAdj).map f).sum = 34)
    (hv : v ∈ vertices) (hval : f v = -2) (hself : oppAdj v = false)
    (hdv : 21 ≤ (vertices.filter oppAdj).length)
    (heig : ((vertices.filter oppAdj).map f).sum =
      -(2 * (((vertices.filter oppAdj).length : Int) - 4))) :
    False := by
  have hop : ∀ x ∈ vertices, f x = -2 → plateauAdj x := by
    intro x hx hneg
    apply forcedAdjOfNegFour (common x) (correction x)
    have hr := hrow x hx hneg
    omega
  exact inconsistentOppositeExtreme vertices f plateauAdj oppAdj v hlo hhi hop hdeg hsum
    hv hval hself hdv heig

end RankFiveSignEigenvectors

#print axioms RankFiveSignEigenvectors.sumLeCountOne
#print axioms RankFiveSignEigenvectors.sumLeLengthAddCountTwo
#print axioms RankFiveSignEigenvectors.countMinusTwoDeficit
#print axioms RankFiveSignEigenvectors.capOppositeAtPlateau
#print axioms RankFiveSignEigenvectors.countValuesAsFilter
#print axioms RankFiveSignEigenvectors.positiveClassBound
#print axioms RankFiveSignEigenvectors.filterAllRetained
#print axioms RankFiveSignEigenvectors.positiveExtremeClassBound
#print axioms RankFiveSignEigenvectors.allOppositeNeighborsAtMostTwo
#print axioms RankFiveSignEigenvectors.negatedLabelSum
#print axioms RankFiveSignEigenvectors.inconsistentOppositeExtreme
#print axioms RankFiveSignEigenvectors.forcedAdjOfNegFour
#print axioms RankFiveSignEigenvectors.inconsistentOppositeFromGramRow

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let localNames := env.constants.foldStage2
    (fun ns name _ => if env.isImportedConst name then ns else ns.push name) (#[] : Array Name)
  let permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in localNames do
    for a in (← collectAxioms n) do
      unless permitted.contains a do
        throwError "Nonstandard proof assumption {a} in {n}"
  logInfo m!"Recursively audited {localNames.size} local declarations."
