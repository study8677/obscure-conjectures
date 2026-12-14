import CircleStraighten1155

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359IVT
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 2500000

theorem plane_near_of_continuous1155 (f : Point R→Point R) (ct : PlaneContinuous f)
    (p : Point R) (e : R) (ep : 0<e) :
    ∃ δ : R,0<δ ∧ ∀ q,Near p q δ→Near (f p) (f q) e := by
  classical
  apply Classical.byContradiction
  intro bad
  have N (n : Nat) : ∃ q,Near p q (approach n)∧¬Near (f p) (f q) e := by
    apply Classical.byContradiction
    intro h
    apply bad
    exact ⟨_,(approach_bounds n).1,fun q ne=>Classical.byContradiction (fun nq=>h ⟨q,ne,nq⟩)⟩
  let s := fun n=>Classical.choose (N n)
  have v (n : Nat) := Classical.choose_spec (N n)
  have c := seq_of_approach p s (fun n=>(v n).1)
  obtain ⟨K,U⟩ := near_seq (f p) (fun n=>f (s n)) (ct s p c) e ep
  exact (v K).2 (U K (by omega))

noncomputable def straightenCircle1155 (r : R) : AffineHomeo where
  to := fun p=>⟨p.x+root (r*r-p.y*p.y),p.y⟩
  inv := fun p=>⟨p.x-root (r*r-p.y*p.y),p.y⟩
  ti := fun p=>point_ext_rc _ _ (by grind only) rfl
  it := fun p=>point_ext_rc _ _ (by grind only) rfl
  ct := fun x p h=>⟨limit_add _ _ _ _ h.1 ((cont_root (cont_sub (cont_const (r*r)) (cont_mul cont_id cont_id))) _ _ h.2),h.2⟩
  ci := fun x p h=>⟨limit_sub _ _ _ _ h.1 ((cont_root (cont_sub (cont_const (r*r)) (cont_mul cont_id cont_id))) _ _ h.2),h.2⟩

theorem straightenCircle_at1155 (r : R) (rp : 0<r) :
    (straightenCircle1155 r).to (⟨0,0⟩ : Point R)=⟨r,0⟩ := by
  have e : r*r-(0:R)*0=r*r := by grind only
  have g := mul_nonneg (show 0≤r by grind only) (show 0≤r by grind only)
  have H := root_spec g
  have rootEq : root (r*r)=r := by
    have z : (root (r*r)-r)*(root (r*r)+r)=0 := by grind only
    have ne : root (r*r)+r≠0 := by have := H.1;grind only
    have zz : (root (r*r)+r)*(root (r*r)-r)=0 := by grind only
    have o := zero_factor_right _ _ ne zz
    grind only
  apply point_ext_rc
  · change 0+root (r*r-0*0)=r
    rw [e,rootEq]
    grind only
  · rfl

theorem straightenCircle_product1155 (r : R) (rp : 0<r) (u : R) (_up : 0<u) (ue : 4*u≤r)
    (z : Point R) (h : Near (⟨0,0⟩ : Point R) z u) :
    let f := (straightenCircle1155 r).to z
    (f.normSq-r*r=z.x*(z.x+2*root (r*r-z.y*z.y))) ∧ 0<z.x+2*root (r*r-z.y*z.y) := by
  change z.x-0<u ∧ 0-z.x<u ∧ z.y-0<u ∧ 0-z.y<u at h
  have U : u<r := by grind only
  have low : -(r/2)<z.y := by grind only
  have high : z.y<r/2 := by grind only
  have S : 0<(r/2-z.y)*(r/2+z.y) :=
    mul_pos (by grind only) (by grind only)
  have big : (r/2)*(r/2)≤r*r-z.y*z.y := by
    have R := mul_nonneg (show 0≤r by grind only) (show 0≤r by grind only)
    grind only
  have b0 : 0≤r*r-z.y*z.y := by
    have := zsq_nonneg (r/2)
    grind only
  have root_b := root_spec b0
  have hB : r/2≤root (r*r-z.y*z.y) :=
    (root_compare (show 0≤r/2 by grind only) b0).mpr big
  constructor
  · change (z.x+root (r*r-z.y*z.y))*(z.x+root (r*r-z.y*z.y))+z.y*z.y-r*r=_
    have := root_b.2
    grind only
  · grind only

#print axioms plane_near_of_continuous1155
#print axioms straightenCircle_product1155
end A359AllOrder
