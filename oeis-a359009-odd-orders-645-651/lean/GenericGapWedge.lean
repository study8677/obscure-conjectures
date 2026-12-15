import RootPowerIntervals
import ClosedWedge1155
import FiniteScalarGap1155
import GridWedge1155

namespace Recovery1155
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 4500000

theorem connected_upper_grid_bound_gap (G : Nat→Point R) (good : Nat→Bool) (n cap : Nat)
    (G0 : G 0=Point.one) (Gn : G n=(⟨-1,0⟩ : Point R))
    (g0 : good 0=true) (gn : good n=true)
    (Gunit : ∀ j≤n,(G j).normSq=1) (Gy : ∀ j≤n,0≤(G j).y)
    (order : ∀ i j,i<j→j≤n→(G j).x<(G i).x)
    (max_gap : ∀ i j,i<j→j≤n→cap<j-i→∃ k,i<k∧k<j∧good k=true)
    (angularBound : R)
    (wedge : ∀ i j,i<j→j≤n→j-i≤cap→
      0<(G i).cross (G j) ∧ 0≤(G i).dot (G j) ∧ angularBound≤(G i).dot (G j))
    (E : PlaneSet) (con : Connected E) (z p q : Point R) (zE : E z)
    (pE : BoxClosure E p) (qE : BoxClosure E q)
    (unit : ∀ x,E x→x.normSq=1) (upper : ∀ x,E x→0<x.y)
    (disj : ∀ j≤n,good j=true→¬E (G j)) :
    (p.sub q).normSq≤2-2*angularBound := by
  classical
  let marks := (List.range (n+1)).filter good
  let X := marks.map (fun j=>(G j).x)
  have put (j : Nat) (jb : j≤n) (g : good j=true) : (G j).x∈X :=
    List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),g⟩,rfl⟩
  have zst (x : Point R) (ex : E x) : -1<x.x∧x.x<1 := by
    have xx := unit x ex
    have yy := mul_pos (upper x ex) (upper x ex)
    simp only [Point.normSq] at xx
    constructor
    · by_cases g : -1<x.x
      · exact g
      · have nz := mul_nonneg (show 0≤-1-x.x by grind only) (show 0≤1-x.x by grind only)
        grind only
    · by_cases g : x.x<1
      · exact g
      · have nz := mul_nonneg (show 0≤x.x-1 by grind only) (show 0≤x.x+1 by grind only)
        grind only
  have avoids (x : Point R) (ex : E x) : x.x∉X := by
    intro e
    obtain ⟨j,J,ej⟩ := List.mem_map.mp e
    obtain ⟨rj,B⟩ := List.mem_filter.mp J
    have jn : j≤n := by have := List.mem_range.mp rj;omega
    have eq := upper_unit_ext1155 (G j) x (Gunit j jn) (unit x ex) (Gy j jn) (by have := upper x ex;grind only) ej
    exact disj j jn B (eq.symm ▸ ex)
  have xm : (-1:R)∈X := by
    have K := put n (by omega) gn
    rwa [Gn] at K
  have xp : (1:R)∈X := by
    have K := put 0 (by omega) g0
    rwa [G0] at K
  obtain ⟨l,u,lm,um,_,lz,zu,_,gap⟩ := finite_gap1155 X (-1) z.x 1 xm xp (zst z zE).1 (zst z zE).2 (avoids z zE)
  have between (x : Point R) (xe : E x) : l≤x.x ∧ x.x≤u := by
    have nzL (y : Point R) (ye : E y) : y.x-l≠0 := fun h=>avoids y ye (by have e : y.x=l := (by grind only);exact e.symm ▸ lm)
    have nzU (y : Point R) (ye : E y) : y.x-u≠0 := fun h=>avoids y ye (by have e : y.x=u := (by grind only);exact e.symm ▸ um)
    have LX := connected_pos_rigid E (fun p=>p.x-l) con (fun _ _ c=>limit_sub _ _ _ _ c.1 (limit_const l))
      nzL z x zE xe (by grind only)
    have UX := connected_neg_rigid E (fun p=>p.x-u) con (fun _ _ c=>limit_sub _ _ _ _ c.1 (limit_const u))
      nzU z x zE xe (by grind only)
    grind only
  have pB := closure_upper_band1155 _ _ pE l u unit (fun x h=>by have := upper x h;grind only) between
  have qB := closure_upper_band1155 _ _ qE l u unit (fun x h=>by have := upper x h;grind only) between
  obtain ⟨i,im,ex⟩ := List.mem_map.mp um
  obtain ⟨j,jm,ey⟩ := List.mem_map.mp lm
  obtain ⟨is,ig⟩ := List.mem_filter.mp im
  obtain ⟨js,jg⟩ := List.mem_filter.mp jm
  have ib : i≤n := by have := List.mem_range.mp is;omega
  have jb : j≤n := by have := List.mem_range.mp js;omega
  have ij : i<j := by
    by_cases yes : i<j
    · exact yes
    · by_cases eq : i=j
      · subst j;grind only
      · have ng := order j i (by omega) ib
        grind only
  have close : j-i≤cap := by
    by_cases h : j-i≤cap
    · exact h
    · obtain ⟨k,ak,kb,g⟩ := max_gap i j ij jb (by omega)
      have x1 := order i k ak (by omega)
      have x2 := order k j kb jb
      have mem := put k (by omega) g
      have F := gap ((G k).x) (by grind only) (by grind only)
      exact False.elim (F mem)
  obtain ⟨ac,ad,acut⟩ := wedge i j ij jb close
  have A := upper_cross_1155 (G i) p (Gunit i ib) pB.1 (Gy i ib) pB.2.1 (by grind only)
  have B := upper_cross_1155 p (G j) pB.1 (Gunit j jb) pB.2.1 (Gy j jb) (by grind only)
  have C := upper_cross_1155 (G i) q (Gunit i ib) qB.1 (Gy i ib) qB.2.1 (by grind only)
  have D := upper_cross_1155 q (G j) qB.1 (Gunit j jb) qB.2.1 (Gy j jb) (by grind only)
  have W := wedge_distance_bound_1155 (G i) (G j) p q (Gunit i ib) (Gunit j jb) pB.1 qB.1 ac ad A B C D
  grind only

#print axioms connected_upper_grid_bound_gap
end Recovery1155
