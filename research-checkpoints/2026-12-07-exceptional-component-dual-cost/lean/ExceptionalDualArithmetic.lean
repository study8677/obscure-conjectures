import Init.Omega

namespace ExceptionalDualArithmetic

def B6 : List (List Int) := [[18,9,12,6,12,6],[9,6,6,3,6,3],
    [12,6,10,5,8,4],[6,3,5,4,4,2],[12,6,8,4,10,5],[6,3,4,2,5,4]]
def B7 : List (List Int) := [[24,12,16,8,18,12,6],[12,7,8,4,9,6,3],
    [16,8,12,6,12,8,4],[8,4,6,4,6,4,2],[18,9,12,6,15,10,5],
    [12,6,8,4,10,8,4],[6,3,4,2,5,4,3]]

def edge (i j : Nat) : Bool :=
  let a:=min i j
  let b:=max i j
  (a==0 && (b==1 || b==2 || b==4)) || (a==2 && b==3) || (4≤a && b==a+1)

def A (i j : Nat) : Int := if i==j then 2 else if edge i j then -1 else 0

def inverseCheck (B : List (List Int)) (den : Int) : Bool :=
  let idx := List.range B.length
  idx.all (fun i => idx.all (fun j =>
    (idx.map (fun k=>A i k * (B[k]!)[j]!)).sum == (if i==j then den else 0)))

theorem inverseSix : inverseCheck B6 3 = true := by decide
theorem inverseSeven : inverseCheck B7 2 = true := by decide

def ternary (n : Nat) : List (List Int) :=
  match n with
  | 0 => [[]]
  | n+1 => (ternary n).flatMap (fun x => [-1,0,1].map (· :: x))

def dot (x y : List Int) : Int := (x.zipWith (· * ·) y).sum
def energy (B : List (List Int)) (x : List Int) : Int := dot x (B.map (dot x))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem minimumSix :
    (ternary 6).all (fun x=> !(x.any (· != 0)) || 4≤energy B6 x) = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem minimumSeven :
    (ternary 7).all (fun x=> !(x.any (· != 0)) || 3≤energy B7 x) = true := by decide

#print axioms B6
#print axioms B7
#print axioms edge
#print axioms A
#print axioms inverseCheck
#print axioms inverseSix
#print axioms inverseSeven
#print axioms ternary
#print axioms dot
#print axioms energy
#print axioms minimumSix
#print axioms minimumSeven
end ExceptionalDualArithmetic
