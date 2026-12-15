import AllOrderDigonClopen
import AllOrderDigonRays

namespace A359AllOrder
open AwgnCompletion IntCap A359Topology Lean.Grind
local notation "R" => RatCompletion

theorem bounded_opposite_face_not_outside
    (A : PlaneSet) (p c : Point R) (r : R)
    (hc : c.x≠0 ∨ c.y≠0) (hp : A p)
    (ho : BoxOpenIn (fun _ => True) A)
    (hf : ∀ q, BoxClosure A q → ¬ A q →
      (q.sub c).normSq=r ∨ (q.add c).normSq=r)
    (hb : ∃ B : R, ∀ q,A q → -B<q.x ∧ q.x<B ∧ -B<q.y ∧ q.y<B) :
    ¬ (r < (p.sub c).normSq ∧ r < (p.add c).normSq) := by
  rintro ⟨h₁,h₂⟩
  let S : PlaneSet := fun q => r < (q.sub c).normSq ∧ r < (q.add c).normSq
  have sep : ∀ q, BoxClosure A q → ¬ A q → ¬ S q := by
    intro q hq hn hs
    have H := hf q hq hn
    have J : r < (q.sub c).normSq ∧ r < (q.add c).normSq := hs
    grind
  obtain ⟨E,Ep,Ec,ES,unb⟩ := opposite_exterior_ray p c r hc h₁ h₂
  obtain ⟨B,H⟩ := hb
  apply unb
  exact ⟨B,fun q Eq =>
    H q (contained_component_of_frontier_disjoint A S ho sep p q hp ⟨E,Ec,ES,Ep,Eq⟩)⟩

#print axioms bounded_opposite_face_not_outside
end A359AllOrder
