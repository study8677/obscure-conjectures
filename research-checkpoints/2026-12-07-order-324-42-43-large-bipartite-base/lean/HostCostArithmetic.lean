import Init.Omega

namespace HostCostArithmetic

theorem insufficient_26 : (45 : Nat)*188 > 26*324 := by decide

theorem unique_large_ranks (r s : Int) (hr : 26≤r) (hs : 26≤s) :
    49 < r+s := by omega

theorem petal_efficiency (r v s t a : Int) (h : r=v+a) (h' : v=s+t)
    (hs : 1≤s) (ha : a≤r-1) (hr : r≤10) :
    t+2*a≤18 := by omega

theorem nonbip_efficiency (r : Int) (hr : r≤12) : 2*(r-1)≤22 := by omega

#print axioms insufficient_26
#print axioms unique_large_ranks
#print axioms petal_efficiency
#print axioms nonbip_efficiency
end HostCostArithmetic
