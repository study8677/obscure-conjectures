import Lean
namespace E6Gap
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000
def scaled : List (List Int) :=
  [[18,9,12,6,12,6],[9,6,6,3,6,3],[12,6,10,5,8,4],
   [6,3,5,4,4,2],[12,6,8,4,10,5],[6,3,4,2,5,4]]
def dot (u v : List Int) : Int := (u.zipWith (·*·) v).sum
def cost (x : List Int) : Int := dot x (scaled.map fun row => dot row x)
def ternary : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => ([-1,0,1]:List Int).flatMap fun v => (ternary n).map fun x=>v::x
theorem gap :
    (ternary 6).all (fun x => cost x == 0 || cost x == 4 || cost x ≥ 6) = true := by decide
theorem numberAtMin : ((ternary 6).filter (fun x=>cost x==4)).length=54 := by decide
#print axioms scaled
#print axioms dot
#print axioms cost
#print axioms ternary
#print axioms gap
#print axioms numberAtMin
end E6Gap
