import Init.Omega
namespace DenseEightArithmetic

def dcap (a b p : Nat) : Nat :=
  ((List.range ((min p a)+1)).map (fun k=>
    k*min b 36+(a-k)*min (if k==p then 8 else 9) b)).foldl max 0

def pass (s p n : Nat) : Bool :=
    let v:=s+8
    let j:=230-n
    let w:=if p==6 then 9 else 45
    5*(w*8*s+v*j)≤36*w*v && (j==0 || 80*s+5*v≤72*v)

def failsDot (s A B m : Int) : Bool :=
    let v:=s+8
    5*(v-8*A-s*B)^2>(36*v-40*s)*((5-m)*v+(A-B)^2)

def negativeCases (s : Nat) : Bool :=
    [(-1,3,4),(-1,4,5),(-2,3,5),(0,3,5)].all
      (fun (a,b,m)=>failsDot s a b m)

def projectionCases (s : Nat) : Bool :=
    if s≤53 then true else
      if s≤56 then (List.range 6).all (fun i =>
        failsDot s i ((i:Int)-5) 5 && failsDot s (-(i:Int)) (5-(i:Int)) 5)
      else [(4,0,4),(4,1,5),(4,-1,5),(5,0,5)].all
        (fun (a,b,m)=>failsDot s a b m)

def traceFails (s n : Int) (c : Int) : Bool :=
  let v:=s+8
  (v-c)*(9*s+288-2*n)>v*(192-2*n+9*v)-(36*v-40*s)

def survives (s : Nat) : List (Nat × Nat) :=
 (List.range 6).flatMap fun h =>
    let p:=h+1
    let lo:=s+7
    let top:=min 230 (min (dcap s 8 p) (dcap 8 s p))
    ((List.range (top+1-lo)).map (fun j=>lo+j)).filterMap (fun n =>
      if pass s p n then some (p,n) else none)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem profileTable :
  (List.range 46).all (fun i =>
    let s:=27+i
    (survives s).all (fun (_,n) => s≥35 && n>2*s+6)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem closingTable :
  (List.range 38).all (fun i =>
    let s:=35+i
    negativeCases s && projectionCases s &&
    (survives s).all (fun (_,n)=>
       if s≤53 then traceFails s n 5 else if s≤56 then traceFails s n 4
       else 9*s>3*94+n)) = true := by decide

#print axioms dcap
#print axioms pass
#print axioms failsDot
#print axioms negativeCases
#print axioms projectionCases
#print axioms traceFails
#print axioms survives
#print axioms profileTable
#print axioms closingTable
end DenseEightArithmetic
