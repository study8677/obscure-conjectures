import Init.Omega

namespace SideFourArithmetic

theorem sideNorm (s : Int) (hs : 32≤s) : 5*(4*s+4)>324 := by omega

theorem noYMass (N Y : Int) (hn : 122≤N) (hy : 0≤Y)
    (h : Y+N=30*4) : False := by omega

theorem twoSiteFloor (k c : Int) (hk : k≤12) (hc : 0≤c)
    (h : 13≤k-c) : False := by omega

theorem residualNorm : (0 : Nat)<36-5*4 ∧ 36-5*4<36 := by decide

#print axioms sideNorm
#print axioms noYMass
#print axioms twoSiteFloor
#print axioms residualNorm
end SideFourArithmetic
