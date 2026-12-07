import Init.Omega
namespace DenseSideArithmetic

def dcap (a b p : Nat) : Nat :=
  ((List.range ((min p a)+1)).map (fun k=>
    k*min b 36 + (a-k)*min (if k==p then 8 else 9) b)).foldl max 0

def cap (s t p : Nat) : Nat :=
  min (min (dcap s t p) (dcap t s p))
    (s*t-((s-1)*(t-9)+(t-p)*(s-9)+1)/2)

def canPass (s t p : Nat) (n : Nat) : Bool :=
  let v:=s+t
  let j:=230-n
  5*( (if p==6 then 9 else 45)*s*t + v*j)≤36*(if p==6 then 9 else 45)*v &&
    (j==0 || 10*s*t+5*v≤72*v)

def passing : List (Nat × Nat × Nat × Nat) :=
  ((List.range 33).flatMap (fun i =>
    let t:=i+9
    ((List.range (83-t-max t (35-t))).flatMap (fun k=>
      let s:=k+max t (35-t)
      if 5*s*t>36*(s+t) then [] else
        (List.range 6).flatMap (fun h=>
          let p:=h+1
          let lo:=s+t-1
          let top:=min 230 (cap s t p)
          ((List.range (top+1-lo)).map (fun u=>lo+u)).filterMap (fun n=>
            if canPass s t p n then some (s,t,p,n) else none))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem table : passing = [(35,9,6,230),(36,9,6,230)] := by decide

theorem closeShape (s : Nat) (h : s=35 ∨ s=36) :
    230>5*s+4 ∧ (s+9-6)*(9*s-136)>(s+9)*(9*(s+9)-268) := by
  rcases h with rfl | rfl <;> decide

#print axioms dcap
#print axioms cap
#print axioms canPass
#print axioms passing
#print axioms table
#print axioms closeShape
end DenseSideArithmetic
