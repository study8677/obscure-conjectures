import Lean

namespace RankFiveMoment

theorem ternaryPopulations
    (neg zeroCount pos m : Nat)
    (hsum : neg = pos)
    (hcount : neg + zeroCount + pos = 192)
    (hm : m = neg + pos) :
    m % 2 = 0 ∧ m ≤ 192 ∧ neg = m / 2 ∧ pos = m / 2 ∧ zeroCount = 192 - m := by
  omega

theorem unitNeedsExtremum
    (neg zeroCount pos : Nat)
    (hcount : neg + zeroCount + pos = 192) :
    neg + pos ≠ 240 := by
  omega

theorem unitPopulations
    (two pos zeroCount neg : Nat)
    (hsum : 2 * two + pos = neg)
    (hcount : two + pos + zeroCount + neg = 192)
    (hm : 4 * two + pos + neg = 240) :
    16 ≤ two ∧ two ≤ 40 ∧
    pos = 120 - 3 * two ∧ neg = 120 - two ∧ zeroCount = 3 * two - 48 := by
  omega

theorem oppositeExtremeBound
    (n : Nat) (hdeficit : 4 * n ≤ 8) :
    n ≤ 2 := by
  omega

theorem extremeClassLower
    (d neighbors size : Nat)
    (hd : 21 ≤ d)
    (hmax : 2 * (d - 4) ≤ d + neighbors)
    (hsize : neighbors + 1 ≤ size) :
    14 ≤ size := by
  omega

theorem unitOppositeContradiction
    (count neighbors d : Nat)
    (hdeficit : 4 * count ≤ 8)
    (hd : 21 ≤ d)
    (hmax : 2 * (d - 4) ≤ d + neighbors)
    (hsize : neighbors + 1 ≤ count) :
    False := by
  omega

theorem integralWithinOne
    (x : Int) (hle : -1 < x) (hge : x < 1) :
    x = 0 := by
  omega

theorem colorInterval
    (ml mh cl ch total low high : Nat)
    (hl : ml ≤ low) (hh : mh ≤ high)
    (hl' : low ≤ ml + cl) (hh' : high ≤ mh + ch)
    (ht : low + high = total) :
    max ml (total - (mh + ch)) ≤ low ∧
    low ≤ min (ml + cl) (total - mh) := by
  omega

theorem refineColorInterval
    (lo hi otherLo otherHi low other : Nat)
    (h0 : lo ≤ low) (h1 : low ≤ hi)
    (h2 : otherLo ≤ other) (h3 : other ≤ otherHi)
    (hsum : low + other = 84) :
    max lo (84 - otherHi) ≤ low ∧ low ≤ min hi (84 - otherLo) := by
  omega

theorem complementaryCapacity
    (total low lowLower high mandatory : Nat)
    (hsum : low + high = total)
    (hl : lowLower ≤ low) (hh : mandatory ≤ high) :
    high - mandatory ≤ total - lowLower - mandatory := by
  omega

theorem classSize
    (degree neighbors size : Nat)
    (hmax : degree - 4 ≤ neighbors)
    (hsize : neighbors + 1 ≤ size) :
    degree - 3 ≤ size := by
  omega

theorem highRequiresNineteen
    (neighbors size : Nat)
    (hmax : 22 - 4 ≤ neighbors)
    (hsize : neighbors + 1 ≤ size) :
    19 ≤ size := by
  omega

theorem signClassLinearBound
    (low high size : Nat)
    (hl : low ≤ 4) (hs : size = low + high)
    (hh : 14 * (6 - low) ≤ high) :
    84 ≤ size + 13 * low := by
  omega

end RankFiveMoment

#print axioms RankFiveMoment.ternaryPopulations
#print axioms RankFiveMoment.unitNeedsExtremum
#print axioms RankFiveMoment.unitPopulations
#print axioms RankFiveMoment.oppositeExtremeBound
#print axioms RankFiveMoment.extremeClassLower
#print axioms RankFiveMoment.unitOppositeContradiction
#print axioms RankFiveMoment.integralWithinOne
#print axioms RankFiveMoment.colorInterval
#print axioms RankFiveMoment.refineColorInterval
#print axioms RankFiveMoment.complementaryCapacity
#print axioms RankFiveMoment.classSize
#print axioms RankFiveMoment.highRequiresNineteen
#print axioms RankFiveMoment.signClassLinearBound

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
