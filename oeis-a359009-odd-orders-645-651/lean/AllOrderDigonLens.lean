import ProjectedCap

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]

def scale (t : F) (v : Point F) : Point F := ⟨t*v.x,t*v.y⟩
def perp (v : Point F) : Point F := ⟨-v.y,v.x⟩

theorem normSq_nonneg (v : Point F) : 0 ≤ v.normSq := by
  have x := zsq_nonneg v.x
  have y := zsq_nonneg v.y
  grind [Point.normSq]

theorem origin_in_opposite_lens (p c : Point F) (r : F)
    (h₁ : (p.sub c).normSq < r) (h₂ : (p.add c).normSq < r) :
    c.normSq < r := by
  have hp := normSq_nonneg p
  have id : (p.sub c).normSq+(p.add c).normSq=2*(p.normSq+c.normSq) := by
    grind [Point.normSq,Point.sub,Point.add]
  grind

theorem exterior_along_opposite_perp (p c v : Point F) (r t : F)
    (ht : 0≤t) (hpc : 0≤p.dot v) (hcv : c.dot v=0)
    (hl : r < (p.sub c).normSq) (hr : r < (p.add c).normSq) :
    r < ((p.add (scale t v)).sub c).normSq ∧
    r < ((p.add (scale t v)).add c).normSq := by
  have hv := normSq_nonneg v
  have ht2 : 0≤t*t := mul_nonneg ht ht
  have hpv := mul_nonneg ht hpc
  have ht2v := mul_nonneg ht2 hv
  have a : ((p.add (scale t v)).sub c).normSq =
      (p.sub c).normSq + 2*(t*(p.dot v)) + (t*t)*v.normSq := by
    have id : c.x*v.x+c.y*v.y=0 := hcv
    grind [Point.normSq,Point.sub,Point.add,Point.dot,scale]
  have b : ((p.add (scale t v)).add c).normSq =
      (p.add c).normSq + 2*(t*(p.dot v)) + (t*t)*v.normSq := by
    have id : c.x*v.x+c.y*v.y=0 := hcv
    grind [Point.normSq,Point.add,Point.dot,scale]
  constructor <;> grind

theorem common_perp (p c : Point F) (hc : c.x≠0 ∨ c.y≠0) :
    ∃ v : Point F, (v.x≠0 ∨ v.y≠0) ∧ 0≤p.dot v ∧ c.dot v=0 := by
  by_cases h : 0≤p.dot (perp c)
  · refine ⟨perp c,?_,h,?_⟩
    · unfold perp
      grind
    · grind [perp,Point.dot]
  · refine ⟨⟨c.y,-c.x⟩,?_,?_,?_⟩
    · grind
    · dsimp [perp,Point.dot] at h ⊢
      grind
    · grind [Point.dot]

#print axioms origin_in_opposite_lens
#print axioms exterior_along_opposite_perp
#print axioms common_perp

end A359AllOrder
