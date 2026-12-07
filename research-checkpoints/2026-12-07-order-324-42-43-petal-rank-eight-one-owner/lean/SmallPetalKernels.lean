import Init.Omega

namespace SmallPetalKernels

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | a+1, b+1 => choose a b + choose a (b+1)

def kraw (n j d : Nat) : Int :=
  ((List.range (j+1)).map fun k =>
    (if k%2=0 then 1 else -1) * (Int.ofNat (choose d k * choose (n-d) (j-k)))).sum

def ker (n d : Nat) (w : List (Nat × Int)) : Int :=
  (w.map fun z => kraw n z.1 d * z.2).sum

def check (r owners : Nat) (a b : Int) (base res : List (Nat × Int)) : Bool :=
  let n := r-owners
  let den := (12 : Int)-r
  decide (ker n 0 base + ker n 0 res = a) &&
    (List.range (n+1)).all fun d =>
      ([0,1] : List Int).all fun g =>
        let num := 4*g-r+2*d
        decide (-den≤num ∧ num≤den → den*ker n d base + num*ker n d res ≤ -b*den)

theorem rank_ten_row : ker 10 0 [(2,1),(8,1),(10,3)] = 93 ∧
    ([3,4,5,6,7] : List Nat).all (fun d => decide (ker 10 d [(2,1),(8,1),(10,3)] = -3)) = true := by decide

theorem rank_nine_row : check 9 1 385 15 [(2,4),(3,1),(8,1)] [(1,12),(2,3),(7,3),(8,12)] = true := by decide

theorem two_owners_rows :
    check 5 2 31 1 [(2,1)] [(1,7),(3,7)] = true ∧
    check 6 2 31 1 [(2,1),(4,1)] [(1,3),(3,3)] = true ∧
    check 7 2 155 5 [(2,5),(4,1)] [(1,20)] = true ∧
    check 8 2 465 15 [(2,14),(4,1)] [(1,40)] = true := by decide

theorem small_bounds : (1+93/3 : Nat) = 32 ∧ (1+385/15 : Nat) = 26 ∧ 32<44 := by decide

#print axioms choose
#print axioms kraw
#print axioms ker
#print axioms check
#print axioms rank_ten_row
#print axioms rank_nine_row
#print axioms two_owners_rows
#print axioms small_bounds
end SmallPetalKernels
