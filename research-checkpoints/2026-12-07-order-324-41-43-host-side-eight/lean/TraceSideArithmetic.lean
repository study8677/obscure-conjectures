import Init.Omega
namespace TraceSideArithmetic

theorem lowerN : (153*45+60*26 : Nat)*5>36*26*45 := by decide

def compatible (s n : Nat) : Bool :=
  5*(9*s*45+(s+9)*(172-n))≤36*45*(s+9)

theorem profileTable :
    (List.range 20).all (fun i =>
      (List.range 60).all (fun j=>
        let s:=17+i
        let n:=113+j
        !compatible s n || (n>3*s+6 &&
          (s+9-4)*(9*s+324-2*n)>(s+9)*(187+9*(s+9)-2*n)))) = true := by decide

#print axioms lowerN
#print axioms compatible
#print axioms profileTable
end TraceSideArithmetic
