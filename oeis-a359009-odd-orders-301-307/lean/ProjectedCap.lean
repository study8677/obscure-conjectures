import IntCapGeometry

namespace IntCap
open Lean.Grind
open Lean.Grind.OrderedRing
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

theorem zsq_nonneg (x : F) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact mul_nonneg h h
  · exact mul_nonneg_of_nonpos_of_nonpos (by grind) (by grind)

theorem square_upper_from_nonneg (x m : F) (hm : 0 ≤ m) (h : x*x ≤ m*m) :
    x ≤ m := by
  by_cases hx : x ≤ m
  · exact hx
  · have g := mul_pos (show 0<x-m by grind) (show 0<x+m by grind)
    grind

theorem square_mono_nonneg (x y : F) (hx : 0 ≤ x) (hxy : x ≤ y) :
    x*x ≤ y*y := by
  have hp := mul_nonneg (show 0≤y-x by grind) (show 0≤y+x by grind)
  grind

theorem lagrange2 (p w : Point F) :
    (w.dot p)*(w.dot p)+(w.cross p)*(w.cross p)=w.normSq*p.normSq := by
  grind [Point.dot,Point.cross,Point.normSq]

theorem square_difference (p w : Point F) :
    (p.sub w).normSq = p.normSq + w.normSq - 2*(w.dot p) := by
  grind [Point.sub,Point.normSq,Point.dot]

theorem scaled_projection_crescent
    (p w : Point F) (R T K M U N : F)
    (hK : 0 < K) (hD : 0 ≤ w.normSq) (hM : 0 ≤ M)
    (hU : U ≤ 0) (hN : 0 ≤ N)
    (hSmall : p.normSq ≤ R) (hLarge : T ≤ (p.sub w).normSq)
    (hMb : (K*K)*(w.normSq*R) ≤ M*M)
    (hUb : K*(w.normSq+R-T) ≤ 2*U)
    (hNb : M*M-U*U ≤ N*N) :
    -M ≤ K*(w.dot p) ∧ K*(w.dot p) ≤ U ∧
      -N ≤ K*(w.cross p) ∧ K*(w.cross p) ≤ N := by
  let x := K*(w.dot p)
  let y := K*(w.cross p)
  have hXY := congrArg (fun z : F => (K*K)*z) (lagrange2 p w)
  have hD' := mul_le_mul_of_nonneg_left hSmall hD
  have hxdy := mul_le_mul_of_nonneg_left hD' (zsq_nonneg K)
  have hXYb : x*x+y*y≤M*M := by
    dsimp [x,y]; grind
  have hXlo : -M ≤ x := by
    have h := square_upper_from_nonneg (-x) M hM (by have := zsq_nonneg y; grind)
    grind
  have hs := square_difference p w
  have hm : 2*(w.dot p) ≤ w.normSq+R-T := by grind
  have hm' := mul_le_mul_of_nonneg_left hm (show 0≤K by grind)
  have hXhi : x≤U := by dsimp [x]; grind
  have hXu := square_mono_nonneg (-U) (-x) (by grind) (by grind)
  have hy : y*y≤N*N := by grind
  have hYhi := square_upper_from_nonneg y N hN hy
  have hYlo' := square_upper_from_nonneg (-y) N hN (by grind)
  have hYlo : -N ≤ y := by grind
  exact ⟨hXlo,hXhi,hYlo,hYhi⟩

#print axioms zsq_nonneg
#print axioms square_upper_from_nonneg
#print axioms square_mono_nonneg
#print axioms lagrange2
#print axioms square_difference
#print axioms scaled_projection_crescent
end IntCap
