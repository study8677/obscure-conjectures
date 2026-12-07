import Init.Omega
namespace R6SideArithmetic

def dcap (a b p : Nat) : Nat :=
  let b₀ := min b 35
  ((List.range (min a p+1)).map (fun k=>k*b₀+(a-k)*min b₀ (if k==p then 8 else 9))).foldl max 0

def check (s t p n : Nat) : Bool :=
 let v:=s+t
 let w:=if p==7 then 9 else 36
 let j:=273-n
 if w*s*t+j*v≤9*w*v && (j==0 || 2*s*t+v≤18*v) then
   let u:=min (4*s-3*t) (3*s)
   45≤v && 6*v<8*(v-7) && n>3*(s-1)+t && u>v &&
   (u-v)^2>(9*v-s*t)*(v+25) &&
   (v-7)*(9*s+27*t-2*n)>v*(168+9*v-2*n)
 else true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem table :
  (List.range 8).all (fun i =>
    let t:=11+i
    (List.range (77-t-max t (36-t))).all (fun j =>
      let s:=j+max t (36-t)
      let v:=s+t
      if s*t>9*v then true else
      (List.range 7).all (fun k =>
        let p:=k+1
        let dcap₀:=min 273 (min (dcap s t p) (dcap t s p))
        let traceCap:=(9*(v-1)+27*p)/2
        let missingCap:=s*t-((s-1)*(t-9)+(t-p)*(s-9)+1)/2
        let U:=min dcap₀ (min traceCap missingCap)
        (List.range (U+1-(v-1))).all (fun z=>check s t p (v-1+z))))) = true := by decide

#print axioms dcap
#print axioms check
#print axioms table
end R6SideArithmetic
