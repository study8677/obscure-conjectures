import Init.Omega
namespace FiveRowContrastArithmetic

structure Params where
  h : Nat
  l : Nat
  k : Nat
  s : Nat
  mixed : Nat

def r23 : Params := ⟨25,4,3,23,12⟩
def r31 : Params := ⟨34,5,11,33,19⟩
def r41 : Params := ⟨43,4,21,41,30⟩
def r32 : Params := ⟨33,3,14,30,23⟩
def r36 : Params := ⟨37,3,18,34,27⟩

def group (q : Params) (c n : Nat) : Option Nat :=
  let t := (10-2*q.l)*n
  let k : Int := (Int.ofNat q.k - Int.ofNat c) * Int.ofNat (n*n*(n-1))
  let disc : Int := Int.ofNat (t*t) + 4*k
  if disc<0 then none else
  let e := min (n*(n-1)/2) ((t+Nat.sqrt disc.toNat)/4)
  let u := 2*e
  if Int.ofNat (u*u) ≤ k + Int.ofNat (t*u) &&
     n*n*c ≤ (c+1)*(q.l*n+u) then some u else none

def allowed (q : Params) (c a b pos neg u v : Nat) : Bool :=
  let f (d : Int) := (d-9)*(d-Int.ofNat q.s)
  let base := f a+f b+Int.ofNat (a+b)-2*Int.ofNat c-
    Int.ofNat ((q.s+9-q.l)*(pos+neg))
  let lo := base+2*(Int.ofNat pos*(2*Int.ofNat c-Int.ofNat b)+
                   Int.ofNat neg*(2*Int.ofNat c-Int.ofNat a))-2*Int.ofNat (pos*neg)
  let hi := base+Int.ofNat (2*(pos*min a q.mixed+neg*min b q.mixed)+u+v)
  lo≤0 && 0≤hi

def outside (c a b : Nat) : Bool :=
  b≥10 || c>9 || (c==9 && (a != 9 || b != 9)) || (a==9 && b==9 && c != 9)
def checkC (q : Params) (adj c : Nat) : Bool :=
  let dmax := q.h-7-adj
  let maxima := ((List.range (dmax-c+1)).map (group q c)).toArray
  (List.range (dmax-c+1)).all fun i =>
    let a := c+i
    (List.range (dmax-a+1)).all fun j =>
      let b := a+j
      if !outside c a b then true else
        (List.range (dmax-b+1)).all fun neg =>
          let pos := neg+j
          match maxima[pos]!, maxima[neg]! with
          | some u, some v => !allowed q c a b pos neg u v
          | _, _ => true

def rowCheck (q : Params) : Bool :=
  (List.range 2).all fun adj =>
    (List.range (q.h-8-adj)).all (fun j => checkC q adj (j+2))

#eval [rowCheck r23,rowCheck r31,rowCheck r41,rowCheck r32,rowCheck r36]

#print axioms Params
#print axioms r23
#print axioms r31
#print axioms r41
#print axioms r32
#print axioms r36
#print axioms group
#print axioms allowed
#print axioms outside
#print axioms checkC
#print axioms rowCheck
end FiveRowContrastArithmetic
