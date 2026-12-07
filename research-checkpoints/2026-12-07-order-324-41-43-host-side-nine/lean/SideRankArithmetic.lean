import Init.Omega
namespace SideRankArithmetic

theorem capFive :
    (List.range 60).all (fun n =>
      let v:=26+n
      6*(2*v-8)^2>9*v*(2*v-4)) = true := by decide

theorem capFour :
    (List.range 56).all (fun n =>
      let v:=30+n
      5*(2*v-8)^2>8*v*(2*v-4)) = true := by decide

theorem sevenSites : (24-9-2 : Nat)^2>7*6*4 := by decide

theorem sizeTen (s : Nat) (h : s=24 ∨ s=25) :
    5*s+5*9<172 ∧ 6*s+4*3<172 ∧ 6*23+4*8<172 := by omega

#print axioms capFive
#print axioms capFour
#print axioms sevenSites
#print axioms sizeTen
end SideRankArithmetic
