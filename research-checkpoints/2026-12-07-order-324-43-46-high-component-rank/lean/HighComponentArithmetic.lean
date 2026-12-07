import Init.Omega

namespace HighComponentArithmetic

def choose2 (n : Nat) : Nat := n*(n-1)/2

def bipCheck : Bool := (List.range 46).all fun s =>
  decide (302 ≤ s*(45-s) → 324 ≤ s*(45-s))

theorem bipartition_budget : bipCheck = true := by decide

theorem deficit_contradicts_bipartite : (3*302+2*(324-302) : Nat)>43*22 := by decide

theorem some_degree_high : (4*302 : Nat)>43*22 := by decide

theorem strong_rank (d r : Int) (h : 24≤d) (bound : d≤2*r-4) : 14≤r := by omega

theorem dominant_rank (d r : Int) (h : 43≤d) (bound : d≤2*r-4) : 24≤r := by omega

theorem no_other_bipartite (s r d : Int) (hs : 24≤s) (sr : s+r≤44)
    (hd : 24≤d) (dmax : d≤r-1) : False := by omega

theorem no_three_strong (a b c : Int) (ha : 24≤a) (hb : 14≤b) (hc : 14≤c) :
    44<a+b+c := by omega

theorem rank24_outside (m : Int) (h : 2*(302-m)+10*m≤946) : m≤42 := by omega

theorem rank25plus_outside (m : Int) (h : 11*m≤946) : m≤86 := by omega

theorem base_capacity (v a r n missing : Int)
    (hm : (v-6)*(v-14) ≤ 2*missing)
    (hn : 2*n = v*(v-1)-2*missing+4*a) (hr : r = v+a) (ha : 0≤a) :
    2*n≤19*r-84 := by
  have e₁ : v*(v-1) - (v-6)*(v-14) = 19*v-84 := by
    simp only [Int.mul_sub, Int.sub_mul]
    omega
  omega

theorem first_rank (r n : Int) (h : 216≤n) (b : 2*n≤19*r-84) : 28≤r := by omega

theorem refined_rank (r n : Int) (h : 250≤n) (b : 2*n≤19*r-84) : 31≤r := by omega

theorem outside_28 (m : Int) (h : 18*m≤946) : m≤52 := by omega

#print axioms choose2
#print axioms bipCheck
#print axioms bipartition_budget
#print axioms deficit_contradicts_bipartite
#print axioms some_degree_high
#print axioms strong_rank
#print axioms dominant_rank
#print axioms no_other_bipartite
#print axioms no_three_strong
#print axioms rank24_outside
#print axioms rank25plus_outside
#print axioms base_capacity
#print axioms first_rank
#print axioms refined_rank
#print axioms outside_28
end HighComponentArithmetic
