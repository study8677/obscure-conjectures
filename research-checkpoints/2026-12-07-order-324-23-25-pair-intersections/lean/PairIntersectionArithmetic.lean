import Init.Omega
namespace PairIntersectionArithmetic

def f (d : Int) : Int := (d-9)*(d-23)
def allowed (a b c n : Int) : Bool :=
  let base := f a+f b+a+b-2*c-28*n
  let lo := base+(if n=0 then 0 else if n=1 then 2*(2*c-b) else 2*(4*c-a-b)-2)
  let hi := base+(if n=0 then 0 else if n=1 then 2*a else 2*(a+b))
  0≥lo && 0≤hi

def table : List (Nat × Nat × Nat × Nat) :=
  (List.range 3).flatMap fun (n : Nat) =>
    (List.range (16 - if n=1 then 1 else 0)).flatMap fun i =>
      let a : Nat := i+5
      let b : Nat := a+(if n=1 then 1 else 0)
      ((List.range (a-4)).filterMap fun j =>
        let c : Nat := j+5
        if allowed (Int.ofNat a) (Int.ofNat b) (Int.ofNat c) (Int.ofNat n) then some (a,b,c,n) else none)

theorem tableExact :
    table = [(9,9,9,0),(8,9,5,1),(8,9,6,1),(8,9,7,1),
      (8,8,5,2),(8,8,6,2),(8,8,7,2)] := by decide

def degreeSum (r q : Nat) : Nat :=
  let w:=r-11
  99+q+w*(w-1+min 3 (11-q))

theorem degreeCaps :
    ([13,14,15] : List Nat).map (fun r =>
      (List.range 8).foldl (fun z i => max z (degreeSum r (i+1))) 0)
    = [115,122,131] := by decide

def allowedFour (a b pos neg : Int) : Bool :=
  let base := f a+f b+a+b-8-28*(pos+neg)+pos*(pos-1)+neg*(neg-1)
  0≥base+2*(pos*(8-b)+neg*(8-a))-2*pos*neg &&
    0≤base+2*(pos*min a 12+neg*min b 12)

def fourTable : List (Nat × Nat × Nat × Nat) :=
  (List.range 3).flatMap fun pos =>
    (List.range (pos+1)).flatMap fun neg =>
      (List.range (17-(pos-neg))).filterMap fun i =>
        let a : Nat := i+4
        let b : Nat := a+pos-neg
        if allowedFour a b pos neg then some (a,b,pos,neg) else none

theorem fourExact :
    fourTable = [(8,9,1,0),(8,8,1,1),(7,9,2,0),(7,8,2,1),(7,7,2,2)] := by decide

#print axioms f
#print axioms allowed
#print axioms table
#print axioms tableExact
#print axioms degreeSum
#print axioms degreeCaps
#print axioms allowedFour
#print axioms fourTable
#print axioms fourExact
end PairIntersectionArithmetic
