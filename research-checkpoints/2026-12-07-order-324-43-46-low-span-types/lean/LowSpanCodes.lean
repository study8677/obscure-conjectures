import Init.Omega

namespace LowSpanCodes

abbrev Vec := Int × Int × Int

def vals : List Int := [-7,-4,-1,2,5,8]
def pairVals : List Int := [-7,-4,-1,2,5]
def triples (q : List Int) : List Vec :=
  q.flatMap fun a => q.flatMap fun b => q.map fun c => (a,b,c)

def determinant (p q r : Int) := 512 + 2*p*q*r - 8*(p*p+q*q+r*r)

def adj (p q r : Int) (x : Vec) : Vec :=
  ((64-r*r)*x.1+(q*r-8*p)*x.2.1+(p*r-8*q)*x.2.2,
   (q*r-8*p)*x.1+(64-q*q)*x.2.1+(p*q-8*r)*x.2.2,
   (p*r-8*q)*x.1+(p*q-8*r)*x.2.1+(64-p*p)*x.2.2)

def dot (x y : Vec) := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2

def codeOK (p q r : Int) (x : Vec) : Bool :=
  let d := determinant p q r
  let y := adj p q r x
  decide (dot x y = 8*d ∧ -d ≤ y.1 ∧ y.1 ≤ d ∧ -d ≤ y.2.1 ∧ y.2.1 ≤ d ∧ -d ≤ y.2.2 ∧ y.2.2 ≤ d)

def extra (p q r : Int) : List Vec :=
  (triples vals).filter fun x =>
    codeOK p q r x && decide (x ≠ (8,p,q) ∧ x ≠ (p,8,r) ∧ x ≠ (q,r,8))

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: t =>
    let l := subsets t
    l ++ l.map (a :: ·)

def pairOK (p q r : Int) (x y : Vec) : Bool :=
  pairVals.any fun a => decide (dot x (adj p q r y) = a * determinant p q r)

def allPairs (p q r : Int) : List Vec → Bool
  | [] => true
  | x::xs => xs.all (pairOK p q r x) && allPairs p q r xs

def bases : List Vec :=
  (triples pairVals).filter fun x =>
    decide (x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2 ∧ 0 < determinant x.1 x.2.1 x.2.2)

def bound (a : Vec) : Bool :=
  let (p,q,r) := a
  (subsets (extra p q r)).all (fun xs => decide (xs.length ≤ 6) || !(allPairs p q r xs))

theorem basis_count : bases.length = 23 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem rank_three_code_bound : bases.all bound = true := by decide

def pairCodes (p : Int) : List (Int × Int) :=
  (vals.flatMap fun x => vals.map fun y => (x,y)).filter fun w =>
    let d := 64 - p*p
    let x := w.1
    let y := w.2
    let u := 8*x-p*y
    let v := 8*y-p*x
    decide (x*u+y*v=8*d ∧ -d≤u ∧ u≤d ∧ -d≤v ∧ v≤d)

theorem planar_codes : pairVals.map (fun p => (pairCodes p).length) = [2,3,2,4,2] := by decide

theorem planar_incompatibility :
    (-7 : Int)*(8*2-2*(-7)) + 2*(8*(-7)-2*2) = -330 ∧
    (-330 : Int) % 60 ≠ 0 := by decide

#print axioms basis_count
#print axioms rank_three_code_bound
#print axioms planar_codes
#print axioms planar_incompatibility
end LowSpanCodes
