import AllOrderDigonCircleNear

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion

theorem point_ext_rc (p q : Point R) (x : p.x=q.x) (y : p.y=q.y) : p=q := by
  cases p
  cases q
  simp_all

theorem zero_factor_right (a b : R) (h : a≠0) (z : a*b=0) : b=0 := by
  have e := Field.mul_inv_cancel (a:=a) h
  have e' : (a*a⁻¹)*b=a⁻¹*(a*b) := by grind
  rw [e,z] at e'
  grind

theorem norm_positive_of_nonzero_coord (p : Point R) (h : p.x≠0 ∨ p.y≠0) : 0<p.normSq := by
  have h₁ := zsq_nonneg p.x
  have h₂ := zsq_nonneg p.y
  rcases h with hx|hy
  · have hz : p.x*p.x≠0 := fun e=>hx (zero_factor_right _ _ hx e)
    grind [Point.normSq]
  · have hz : p.y*p.y≠0 := fun e=>hy (zero_factor_right _ _ hy e)
    grind [Point.normSq]

theorem perpendicular_spans (n w : Point R) (hn : n.x≠0 ∨ n.y≠0)
    (hw : n.dot w=0) : ∃ t : R, scale t (perp n)=w := by
  by_cases hx : n.x≠0
  · let t := w.y/n.x
    have y : t*n.x=w.y := AwgnFieldToolkit.div_mul_cancel hx
    have z : n.x*(w.x-t*(-n.y))=0 := by grind [Point.dot]
    have x := zero_factor_right _ _ hx z
    exact ⟨t,point_ext_rc _ _ (by grind [scale,perp]) (by grind [scale,perp])⟩
  · have hy : -n.y≠0 := by grind
    let t := w.x/(-n.y)
    have x : t*(-n.y)=w.x := AwgnFieldToolkit.div_mul_cancel hy
    have z : (-n.y)*(w.y-t*n.x)=0 := by grind [Point.dot]
    have y := zero_factor_right _ _ hy z
    exact ⟨t,point_ext_rc _ _ (by grind [scale,perp]) (by grind [scale,perp])⟩

theorem circle_intersection_at_most_two (a b p : Point R) (r s : R)
    (distinct : a≠b ∨ r≠s)
    (pa : circlePower a r p=0) (pb : circlePower b s p=0) :
    ∃ z : Point R, ∀ q, circlePower a r q=0→circlePower b s q=0→q=p∨q=z := by
  have diff : a≠b := by
    intro E
    subst b
    unfold circlePower at pa pb
    exact distinct.elim (fun h=>h rfl) (fun h=>h (by grind))
  let n := b.sub a
  let v := perp n
  have nz : n.x≠0 ∨ n.y≠0 := by
    by_cases q : n.x≠0
    · exact Or.inl q
    · by_cases w : n.y≠0
      · exact Or.inr w
      · exfalso
        apply diff
        exact point_ext_rc _ _ (by unfold n Point.sub at q;grind) (by unfold n Point.sub at w;grind)
  have nv : v.normSq≠0 := by
    have kn := norm_positive_of_nonzero_coord n nz
    have e : v.normSq=n.normSq := by grind [perp,Point.normSq]
    grind
  let t₀ := (-(2*((p.sub a).dot v)))/v.normSq
  let z := p.add (scale t₀ v)
  refine ⟨z,?_⟩
  intro q qa qb
  have h : n.dot (q.sub p)=0 := by
    unfold circlePower at pa pb qa qb
    grind [Point.dot,Point.normSq,Point.sub]
  obtain ⟨t,ht⟩ := perpendicular_spans n (q.sub p) nz h
  have qe : q=p.add (scale t v) := by
    have hx := congrArg Point.x ht
    have hy := congrArg Point.y ht
    apply point_ext_rc <;> grind [Point.sub,Point.add]
  by_cases zero : t=0
  · left
    rw [qe,zero]
    apply point_ext_rc <;> grind [Point.add,scale]
  · right
    have equ : t*(t*v.normSq+2*((p.sub a).dot v))=0 := by
      rw [qe] at qa
      unfold circlePower at pa qa
      grind [Point.add,Point.sub,Point.normSq,Point.dot,scale]
    have T := zero_factor_right _ _ zero equ
    have T₀ : t₀*v.normSq=-(2*((p.sub a).dot v)) :=
      AwgnFieldToolkit.div_mul_cancel nv
    have eq := zero_factor_right v.normSq (t-t₀) nv (by grind)
    have eq' : t=t₀ := by grind
    simpa only [qe,eq'] using (show p.add (scale t₀ v)=z by rfl)

#print axioms circle_intersection_at_most_two
end A359AllOrder
