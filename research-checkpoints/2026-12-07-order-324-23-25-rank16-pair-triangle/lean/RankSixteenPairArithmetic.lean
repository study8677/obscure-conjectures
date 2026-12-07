import Init.Omega
namespace RankSixteenPairArithmetic

def chooseTwo (n : Nat) : Nat := n*(n-1)/2
def chooseThree (n : Nat) : Nat := n*(n-1)*(n-2)/6

def degrees : Nat → Nat → Nat → Nat → List (List Nat)
  | 0, _, s, _ => if s=0 then [[]] else []
  | n+1, lo, s, w =>
    (List.range 10).flatMap fun d =>
      if lo ≤ d && d*(n+1) ≤ s && s ≤ d+9*n && chooseTwo d ≤ w then
        (degrees n d (s-d) (w-chooseTwo d)).map (d :: ·)
      else []

def select : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, i::is => ((select k is).map (i :: ·)) ++ select (k+1) is

def insertSorted (v : Nat) : List Nat → List Nat
  | [] => [v]
  | h::t => if v ≤ h then v::h::t else h::insertSorted v t

def cheapest (n : Nat) (xs : List Nat) : List Nat :=
  xs.foldl (fun heap x => (insertSorted x heap).take n) []

def bound (e : Nat) (d : List Nat) : Nat :=
  let indices := List.range 10
  let pairs := (select 2 indices).map fun t => (t.map fun i => d[i]!).sum
  let triples := select 3 indices
  let signed := indices.flatMap fun y =>
    (triples.filter fun t => !t.contains y &&
      d[y]! ≤ (t.filter fun i => d[i]! > 0).length).map
      fun t => (t.map fun i => d[i]!).sum-d[y]!
  let counts := pairs ++ pairs ++ pairs ++ signed ++
    List.replicate (chooseThree (e-14)) ((d.take 3).sum)
  (d.map chooseTwo).sum + (cheapest (23-e) counts).sum

def row (e : Nat) : Nat × Nat × Nat × Nat :=
  let ds := degrees 10 0 (2*e) (43+e)
  (e, ds.length, ds.foldl (fun n d => min n (bound e d)) 999, 43+e)

theorem rectangleOverlap : (List.range 4).all
    (fun r => (List.range (4-r)).all (fun s => r*s≤2)) = true := by decide
theorem slotArithmetic : 16<3*8-3*2 ∧ 23<2+12+3+8 ∧
    ([17,18,19,20] : List Nat).map (fun e => chooseThree (e-14)) = [1,4,10,20] := by decide
theorem window (m e δ : Int) (hm : 64≤m) (he : e≤20)
    (hδ : 12≤δ) (hh : m=60-δ+e) : 16≤e ∧ δ≤e-4 ∧ δ-10≤6 := by omega

def pairStep (dp : List Nat) (c : Nat) : List Nat :=
  (List.range 8).map fun k =>
    (List.range (min 3 k+1)).foldl (fun best r =>
      min best (dp[k-r]! + r*c + if r=3 then 3 else 0)) 999

def pairBound (d : List Nat) : Nat :=
  let costs := (select 2 (List.range 10)).map fun t => (t.map fun i => d[i]!).sum
  let dp := costs.foldl pairStep (0::List.replicate 7 999)
  (d.map chooseTwo).sum + dp[7]!

def pairRow : Nat × Nat × Nat × Nat :=
  let ds := degrees 10 0 32 59
  (16, ds.length, ds.foldl (fun n d => min n (pairBound d)) 999, 59)

theorem uncovered :
    (List.range 4).all (fun r =>
      (List.range (4-r)).all (fun s => 17≤18+r-r*s)) = true := by decide

#eval ([17,18,19,20] : List Nat).map row ++ [pairRow]

#print axioms chooseTwo
#print axioms chooseThree
#print axioms degrees
#print axioms select
#print axioms insertSorted
#print axioms cheapest
#print axioms bound
#print axioms row
#print axioms rectangleOverlap
#print axioms slotArithmetic
#print axioms window
#print axioms pairStep
#print axioms pairBound
#print axioms pairRow
#print axioms uncovered
end RankSixteenPairArithmetic
