import Std

def ceiling (a b : Int) : Int := -((-a)/b)

def sideBound (m n L s : Int) : Int :=
  let w := (9*n-m)*(n-1)
  max (Int.ofNat s.natAbs) (max (ceiling (w+s.natAbs) n) (ceiling (w*L+s*s) (n*L)))

def marks (m a b e k L : Int) : Int :=
  let lo := ceiling (e-k*L) b
  let hi := (e+k*L)/b
  (List.range (hi-lo+1).toNat).foldl
    (fun v (x : Nat) =>
      let d := lo+(x : Int)
      min v (sideBound e a L (a*(m-d)-e) + sideBound e b L (b*d-e))) 1000000

def lowerRatio (m a b e c k n d : Int) : Prop :=
    let v := a+b
    ((2*e-9*(v-1))*v*325 + (v-k)*c*325 - (m-9)*a*b*m)*d =
      n*(m-14)*v*325

theorem examples :
    marks 39 8 42 84 2 241 = 452 ∧ marks 39 5 53 63 2 241 = 507 ∧
    marks 39 6 52 84 2 241 = 485 ∧ marks 39 10 14 82 2 241 = 262 ∧
    marks 39 9 15 84 2 241 = 237 ∧ marks 35 7 45 77 2 171 = 440 := by
  decide +kernel

theorem ratios :
    lowerRatio 39 8 42 84 452 2 17091 3125 ∧
    lowerRatio 39 10 14 82 262 2 1057 150 ∧
    lowerRatio 39 9 15 84 237 2 158 25 := by
  unfold lowerRatio
  decide

#print axioms ceiling
#print axioms sideBound
#print axioms marks
#print axioms lowerRatio
#print axioms examples
#print axioms ratios
