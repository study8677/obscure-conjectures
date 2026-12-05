import Lean

namespace RankFiveSignClass

theorem lowerTimesLengthLeSum
    (d : Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, d ≤ x) :
    d * xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have hx : d ≤ x := h x (by simp)
    have ht : ∀ y ∈ tail, d ≤ y := by
      intro y hy
      exact h y (by simp [hy])
    have hrec := ih ht
    simp only [List.length_cons, Nat.mul_succ, List.sum_cons]
    omega

theorem neighborDegreeProduct
    (t a edges : Nat) (ds : List Nat)
    (hlen : ds.length = a)
    (hlow : ∀ d ∈ ds, t + 2 - a ≤ d)
    (hcover : ds.sum ≤ edges) :
    a * (t + 2 - a) ≤ edges := by
  have h := lowerTimesLengthLeSum (t + 2 - a) ds hlow
  rw [hlen, Nat.mul_comm] at h
  exact Nat.le_trans h hcover

theorem highClassProductFloor
    (t a : Nat)
    (ht : 14 ≤ t) (ht' : t ≤ 18)
    (ha : t - 12 ≤ a) (ha' : a ≤ 14) :
    14 * (t - 12) ≤ a * (t + 2 - a) := by
  have atMost : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨
    a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨
    a = 13 ∨ a = 14 := by omega
  rcases atMost with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem highClassSupport
    (low degree high : Nat) (ds : List Nat)
    (hl : low ≤ 4)
    (ha : 6 - low ≤ degree) (hb : degree ≤ 14)
    (hlen : ds.length = degree)
    (hm : ∀ d ∈ ds, (18 - low) + 2 - degree ≤ d)
    (hcover : ds.sum ≤ high) :
    14 * (6 - low) ≤ high := by
  have h1 := highClassProductFloor (18 - low) degree (by omega) (by omega) (by omega) hb
  have h2 := neighborDegreeProduct (18 - low) degree high ds hlen hm hcover
  have h3 := Nat.le_trans h1 h2
  omega

theorem lowCountRounded
    (n low : Nat) (hn : 84 ≤ n + 13 * low) :
    (84 - n + 12) / 13 ≤ low := by
  omega

theorem narrowDegreeEndpoints
    (low a high : Nat)
    (hl : low ≤ 4)
    (ha : 6 - low ≤ a) (hb : a ≤ 14)
    (hh : high < 13 * ((6 - low) + 1))
    (hprod : a * ((18 - low) + 2 - a) ≤ high) :
    a = 6 - low ∨ a = 14 := by
  have atMost : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨
    a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨
    a = 13 ∨ a = 14 := by omega
  rcases atMost with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem sumMapAdd
    (xs : List Nat) (f g : Nat → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    simp [ih, Nat.add_assoc, Nat.add_left_comm]

theorem sumIndicatorCount
    (xs : List Nat) (y : Nat) :
    (xs.map (fun x => if x == y then 1 else 0)).sum = xs.count y := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons]
    omega

theorem distinctEndpointDegreeSum
    (endpoints neighbors : List Nat) (hn : neighbors.Nodup) :
    (neighbors.map (fun y => endpoints.count y)).sum ≤ endpoints.length := by
  induction endpoints with
  | nil =>
    have hz : (neighbors.map (fun y => ([] : List Nat).count y)).sum = 0 := by
      induction neighbors with
      | nil => simp
      | cons x t ih => simp_all
    exact Nat.le_of_eq hz
  | cons e tail ih =>
    have hcount : ∀ y, (e :: tail).count y = tail.count y + (if e == y then 1 else 0) := by
      intro y
      simp [List.count_cons]
    have hb : neighbors.count e ≤ 1 := (List.nodup_iff_count.mp hn) e
    have hind : (neighbors.map (fun y => if e == y then 1 else 0)).sum = neighbors.count e := by
      simpa only [BEq.comm] using sumIndicatorCount neighbors e
    simp only [hcount, sumMapAdd, hind, List.length_cons]
    omega

theorem explicitBipartiteEndpointBound
    (low a : Nat)
    (edges : List (Nat × Nat)) (neighbors : List Nat)
    (hlo : low ≤ 4)
    (ha : 6 - low ≤ a) (hb : a ≤ 14)
    (hn : neighbors.Nodup) (hlen : neighbors.length = a)
    (hmin : ∀ y ∈ neighbors, (18 - low) + 2 - a ≤ (edges.map Prod.snd).count y) :
    14 * (6 - low) ≤ edges.length := by
  let ds := neighbors.map (fun y => (edges.map Prod.snd).count y)
  have hdlen : ds.length = a := by simp [ds, hlen]
  have hds : ∀ d ∈ ds, (18 - low) + 2 - a ≤ d := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨y, hy, rfl⟩
    exact hmin y hy
  have hcover : ds.sum ≤ edges.length := by
    simpa [ds] using distinctEndpointDegreeSum (edges.map Prod.snd) neighbors hn
  exact highClassSupport low a edges.length ds hlo ha hb hdlen hds hcover

end RankFiveSignClass

#print axioms RankFiveSignClass.lowerTimesLengthLeSum
#print axioms RankFiveSignClass.neighborDegreeProduct
#print axioms RankFiveSignClass.highClassProductFloor
#print axioms RankFiveSignClass.highClassSupport
#print axioms RankFiveSignClass.lowCountRounded
#print axioms RankFiveSignClass.narrowDegreeEndpoints
#print axioms RankFiveSignClass.sumMapAdd
#print axioms RankFiveSignClass.sumIndicatorCount
#print axioms RankFiveSignClass.distinctEndpointDegreeSum
#print axioms RankFiveSignClass.explicitBipartiteEndpointBound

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
