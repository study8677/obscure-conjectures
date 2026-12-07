import Init.Omega
namespace SmallComplementArithmetic

def bound (m : Nat) : Nat :=
  let delta:=m-25
  if delta≤1 then m/2 else (m+3*delta-1)/2

theorem exact :
    ([25,26,27,28] : List Nat).map bound=[12,13,16,18] := by decide
theorem contradictionTable :
    ([25,26,27,28] : List Nat).all (fun m => bound m<m-9)=true := by decide
theorem deletion (m t D : Nat) (ht : t≤m) (hD : t≤D) :
    t+(m-t)/2≤(m+D)/2 := by omega

#print axioms bound
#print axioms exact
#print axioms contradictionTable
#print axioms deletion
end SmallComplementArithmetic
