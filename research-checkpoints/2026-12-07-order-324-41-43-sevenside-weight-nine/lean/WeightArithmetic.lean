import Init.Omega
namespace WeightArithmetic

theorem safeContrast (k co : Int) (hc : 0≤co) (h : 9≤k-co) : 9≤k := by omega
theorem zeroComark (co : Int) (hc : 0≤co) (h : 9≤9-co) : co=0 := by omega

def dual (s N : Nat) : Int × Int × Int × Int × Int :=
   if s==22 then (29,410,440,-484,-29)
   else if N==100 then (-12,159,200,-182,-200)
   else if N==101 then (0,6,7,-7,-4)
   else (4,53,57,-63,-4)

def singleCheck (s n : Nat) : Bool :=
  let (a,b,c,d,e):=dual s n
  let v : Int := s+7
  let dr : Int := 36*v-35*s
  (List.range 9).all (fun i => (List.range 9).all (fun j => (List.range 5).all (fun m =>
    let A : Int := (i:Int)-4
    let B : Int := (j:Int)-4
    let S:=A-B
    let dot:=v-7*A-s*B
    if A.natAbs+B.natAbs≤m && ((m:Int)-A-B)%2==0 &&
      5*dot^2≤dr*((4-(m:Int))*v+S^2) then
      a*v^2+b*A*v^2+c*B*v^2+d*(m*v-S^2)*v+e*dot^2≤0
    else true)))

theorem individualCertificates :
  [(21,100),(21,101),(21,102),(21,103),(22,104),(22,105),(22,106),(22,107)].all
    (fun (s,n)=>singleCheck s n) = true := by decide

#print axioms safeContrast
#print axioms zeroComark
#print axioms dual
#print axioms singleCheck
#print axioms individualCertificates
end WeightArithmetic
