import Init.Omega
namespace OddBase325Arithmetic
def c2 (x : Nat) : Nat := x*(x-1)/2

def optionCap (L B K r j e p : Nat) : Nat :=
  let k:=r-j
  let D:=if r==12 then 8+p else r-1-((r-1+2-p)%2)
  if (r*p)%2 != 0 || B+e>2*((k-2)*e+K*(L-e)+c2 (L-e)) || 2*e>k*D then 0 else
    let qmax:=min (j*min D (k-((k+2-p)%2))) (k*D-2*e)
    let u:=(j*p)%2
    if qmax<u || (k==0 && u==1) then 0 else
      e+qmax-((qmax+2-u)%2)

def cap (L B K r : Nat) : Nat :=
  let js:=if r==12 then [4] else List.range (r+1)
  js.foldl (fun m j =>
    (List.range (min L (c2 (r-j))/2+1)).foldl (fun m i =>
      max m (max (optionCap L B K r j (2*i) 0) (optionCap L B K r j (2*i) 1))) m) 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem table :
    ([10,11,12] : List Nat).map (cap 32 488 17)=[41,50,50] ∧
    ([10,11,12] : List Nat).map (cap 36 684 21)=[42,52,50] := by decide

#print axioms c2
#print axioms optionCap
#print axioms cap
#print axioms table
end OddBase325Arithmetic
