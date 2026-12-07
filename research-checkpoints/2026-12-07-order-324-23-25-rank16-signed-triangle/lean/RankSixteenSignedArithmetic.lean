import Init.Omega
namespace RankSixteenSignedArithmetic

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
    List.replicate (chooseThree (e-15)) ((d.take 3).sum)
  (d.map chooseTwo).sum + (cheapest (23-e) counts).sum

def row (e : Nat) : Nat × Nat × Nat × Nat :=
  let ds := degrees 10 0 (2*e) (43+e)
  (e, ds.length, ds.foldl (fun n d => min n (bound e d)) 999, 43+e)

theorem rectangleOverlap : (List.range 4).all
    (fun r => (List.range (4-r)).all (fun s => r*s≤2)) = true := by decide
theorem slotArithmetic : 15<3*8-3*2 ∧ 15<14+2 ∧
    ([17,18,19,20] : List Nat).map (fun e => chooseThree (e-15)) = [0,1,4,10] := by decide
theorem window (m e δ : Int) (hm : 65≤m) (he : e≤20)
    (hδ : 12≤δ) (hh : m=60-δ+e) : 17≤e ∧ δ≤e-5 ∧ δ-10≤5 := by omega

#eval ([17,18,19,20] : List Nat).map row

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
end RankSixteenSignedArithmetic
