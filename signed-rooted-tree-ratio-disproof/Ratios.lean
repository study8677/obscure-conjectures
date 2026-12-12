import Std

namespace SignedTreeRatios

def fAt (fs : Array Nat) (i : Nat) : Nat := fs[i]?.getD 0
def tAt (ts : Array Nat) (i : Nat) : Nat := ts[i]?.getD 0

def nextTree (fs : Array Nat) (n : Nat) : Nat :=
  let convolution := ((List.range n).map fun k => fAt fs k * fAt fs (n-1-k)).sum
  let diagonal := if (n-1)%2=0 then fAt fs ((n-1)/2) else 0
  (convolution+diagonal)/2

def weightedDivisorSum (ts : Array Nat) (k : Nat) : Nat :=
  ((List.range k).map fun i =>
    let d := i+1
    if k%d=0 then d * tAt ts d else 0).sum

def nextForest (ts fs : Array Nat) (n : Nat) : Nat :=
  (((List.range n).map fun i =>
    let k := i+1
    weightedDivisorSum ts k * fAt fs (n-k)).sum)/n

def table : Nat → Array Nat × Array Nat
  | 0 => (#[0],#[1])
  | k+1 =>
    let (ts, fs) := table k
    let ts' := ts.push (nextTree fs (k+1))
    (ts',fs.push (nextForest ts' fs (k+1)))

def treeCount (n : Nat) : Nat := tAt (table n).1 n
def forestCount (n : Nat) : Nat := fAt (table n).2 n

theorem exact_prefix :
    (table 10).1=#[0,1,1,3,7,21,60,189,595,1948,6455] ∧
    (table 10).2=#[1,1,2,5,13,37,111,345,1105,3624,12099] := by decide

theorem first_drop : treeCount 4*treeCount 2 < treeCount 3*treeCount 3 := by decide
theorem second_drop : treeCount 6*treeCount 4 < treeCount 5*treeCount 5 := by decide

theorem third_drop : treeCount 8*treeCount 6 < treeCount 7*treeCount 7 := by decide

theorem not_all_increasing :
    ¬ ∀ n : Nat, 2 ≤ n → treeCount n*treeCount n ≤ treeCount (n+1)*treeCount (n-1) := by
  intro h
  exact Nat.not_le_of_gt first_drop (h 3 (by decide))

end SignedTreeRatios
