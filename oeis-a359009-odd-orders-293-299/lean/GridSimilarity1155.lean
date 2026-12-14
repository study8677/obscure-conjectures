import CircleStraighten1155
import AllOrderDigonPolygon

namespace Recovery1155
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 3500000

noncomputable def gridSimilarity1155 (c b : Point R) (bn : b.normSq≠0) : AffineHomeo where
  to := fun q=>c.add (alignCircle (conj b) q)
  inv := fun q=>alignCircleInv (conj b) (q.sub c)
  ti := fun p=>by
    have n : (conj b).normSq≠0 := by rwa [conj_norm]
    rw [align_right1155 _ _ n]
    apply point_ext_rc <;> simp only [Point.add,Point.sub] <;> grind only
  it := fun p=>by
    have y : (c.add (alignCircle (conj b) p)).sub c=alignCircle (conj b) p := by
      apply point_ext_rc <;> simp only [Point.add,Point.sub] <;> grind only
    have n : (conj b).normSq≠0 := by rwa [conj_norm]
    rw [y,align_left1155 _ _ n]
  ct := fun x q h=>by
    let d := conj b
    have z := limit_add _ _ _ _ (limit_mul _ _ _ _ (limit_const d.x) h.1)
      (limit_mul _ _ _ _ (limit_const d.y) h.2)
    have w := limit_sub _ _ _ _ (limit_mul _ _ _ _ (limit_const d.x) h.2)
      (limit_mul _ _ _ _ (limit_const d.y) h.1)
    exact ⟨limit_add _ _ _ _ (limit_const c.x) z,limit_add _ _ _ _ (limit_const c.y) w⟩
  ci := fun x q h=>by
    let d := conj b
    have a := limit_sub _ _ _ _ h.1 (limit_const c.x)
    have b' := limit_sub _ _ _ _ h.2 (limit_const c.y)
    have z := limit_sub _ _ _ _ (limit_mul _ _ _ _ (limit_const d.x) a)
      (limit_mul _ _ _ _ (limit_const d.y) b')
    have w := limit_add _ _ _ _ (limit_mul _ _ _ _ (limit_const d.y) a)
      (limit_mul _ _ _ _ (limit_const d.x) b')
    exact ⟨limit_mul _ _ _ _ z (limit_const d.normSq⁻¹),limit_mul _ _ _ _ w (limit_const d.normSq⁻¹)⟩

theorem gridSimilarity_to1155 (c b q : Point R) (bn : b.normSq≠0) :
    (gridSimilarity1155 c b bn).to q=c.add (turn b q) := by
  apply point_ext_rc <;> simp only [gridSimilarity1155,alignCircle,conj,Point.dot,Point.cross,Point.add,turn,Point.cmul] <;> grind only

theorem turn_norm_all1155 (b p : Point R) : (turn b p).normSq=b.normSq*p.normSq := by
  simp only [turn,Point.cmul,Point.normSq]
  grind only

theorem similarity_distance1155 (c b p q : Point R) (bn : b.normSq≠0) :
    ((gridSimilarity1155 c b bn).to p |>.sub ((gridSimilarity1155 c b bn).to q)).normSq =
       b.normSq*(p.sub q).normSq := by
  rw [gridSimilarity_to1155,gridSimilarity_to1155,←turn_norm_all1155]
  congr 1
  apply point_ext_rc <;> simp only [turn,Point.add,Point.sub,Point.cmul] <;> grind only

noncomputable def conjugateIso1155 : AffineHomeo where
  to := conj
  inv := conj
  ti := conj_twice
  it := conj_twice
  ct := fun _ _ h=>⟨h.1,limit_neg _ _ h.2⟩
  ci := fun _ _ h=>⟨h.1,limit_neg _ _ h.2⟩

theorem conjugate_distance1155 (p q : Point R) :
    ((conj p).sub (conj q)).normSq=(p.sub q).normSq := by
  simp only [Point.normSq,Point.sub,conj]
  grind only

#print axioms similarity_distance1155
end Recovery1155
