import AllOrderDigonAffine
import CrossLocally1155
import CrossPowerProduct1155

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359IVT
local notation "R" => RatCompletion
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

noncomputable def alignCircle (b p : Point R) : Point R :=
  ⟨b.dot p,b.cross p⟩
noncomputable def alignCircleInv (b q : Point R) : Point R :=
  ⟨(b.x*q.x-b.y*q.y)/b.normSq,(b.y*q.x+b.x*q.y)/b.normSq⟩

theorem align_left1155 (b p : Point R) (bn : b.normSq≠0) :
    alignCircleInv b (alignCircle b p)=p := by
  have x : b.x*(b.dot p)-b.y*(b.cross p)=p.x*b.normSq := by
    simp only [Point.dot,Point.cross,Point.normSq]
    grind only
  have y : b.y*(b.dot p)+b.x*(b.cross p)=p.y*b.normSq := by
    simp only [Point.dot,Point.cross,Point.normSq]
    grind only
  apply point_ext_rc
  · change (b.x*(b.dot p)-b.y*(b.cross p))/b.normSq=p.x
    rw [x]
    have C := AwgnFieldToolkit.div_mul_cancel (a:=p.x*b.normSq) bn
    have Z : b.normSq*((p.x*b.normSq)/b.normSq-p.x)=0 := by grind only
    have F := zero_factor_right _ _ bn Z
    grind only
  · change (b.y*(b.dot p)+b.x*(b.cross p))/b.normSq=p.y
    rw [y]
    have C := AwgnFieldToolkit.div_mul_cancel (a:=p.y*b.normSq) bn
    have Z : b.normSq*((p.y*b.normSq)/b.normSq-p.y)=0 := by grind only
    have F := zero_factor_right _ _ bn Z
    grind only

theorem align_right1155 (b q : Point R) (bn : b.normSq≠0) :
    alignCircle b (alignCircleInv b q)=q := by
  let D := b.normSq
  have a := AwgnFieldToolkit.div_mul_cancel (a:=b.x*q.x-b.y*q.y) bn
  have k := AwgnFieldToolkit.div_mul_cancel (a:=b.y*q.x+b.x*q.y) bn
  apply point_ext_rc
  · change b.x*((b.x*q.x-b.y*q.y)/D)+b.y*((b.y*q.x+b.x*q.y)/D)=q.x
    have Q : (b.x*((b.x*q.x-b.y*q.y)/D)+b.y*((b.y*q.x+b.x*q.y)/D)-q.x)=0 := by
      apply zero_factor_right D _ bn
      dsimp [D] at *
      simp only [Point.normSq] at a k ⊢
      grind only
    grind only
  · change b.x*((b.y*q.x+b.x*q.y)/D)-b.y*((b.x*q.x-b.y*q.y)/D)=q.y
    have Q : (b.x*((b.y*q.x+b.x*q.y)/D)-b.y*((b.x*q.x-b.y*q.y)/D)-q.y)=0 := by
      apply zero_factor_right D _ bn
      dsimp [D] at *
      simp only [Point.normSq] at a k ⊢
      grind only
    grind only

noncomputable def alignCarrier1155 (a : Carrier) (p : Point R) (pa : a.has p) : AffineHomeo := by
  let b := p.sub a.center
  have B : b.normSq=a.rsq := by
    change b.normSq-a.rsq=0 at pa
    grind only
  have bn : b.normSq≠0 := by rw [B];have := a.positive;grind only
  exact {
    to := fun q=>alignCircle b (q.sub a.center)
    inv := fun q=>(alignCircleInv b q).add a.center
    ti := fun q=>by
      have E : ((alignCircleInv b q).add a.center).sub a.center=alignCircleInv b q := by
        apply point_ext_rc <;> simp only [Point.add,Point.sub] <;> grind only
      rw [E,align_right1155 b q bn]
    it := fun q=>by
      rw [align_left1155 _ _ bn]
      apply point_ext_rc <;> simp only [Point.add,Point.sub] <;> grind only
    ct := fun x q h=>by
      have v := limit_sub _ _ _ _ h.1 (limit_const a.center.x)
      have w := limit_sub _ _ _ _ h.2 (limit_const a.center.y)
      exact ⟨limit_add _ _ _ _ (limit_mul _ _ _ _ (limit_const b.x) v) (limit_mul _ _ _ _ (limit_const b.y) w),
        limit_sub _ _ _ _ (limit_mul _ _ _ _ (limit_const b.x) w) (limit_mul _ _ _ _ (limit_const b.y) v)⟩
    ci := fun x q h=>by
      have v := limit_sub _ _ _ _ (limit_mul _ _ _ _ (limit_const b.x) h.1)
        (limit_mul _ _ _ _ (limit_const b.y) h.2)
      have w := limit_add _ _ _ _ (limit_mul _ _ _ _ (limit_const b.y) h.1)
        (limit_mul _ _ _ _ (limit_const b.x) h.2)
      exact ⟨limit_add _ _ _ _ (limit_mul _ _ _ _ v (limit_const (b.normSq)⁻¹)) (limit_const a.center.x),
        limit_add _ _ _ _ (limit_mul _ _ _ _ w (limit_const (b.normSq)⁻¹)) (limit_const a.center.y)⟩ }

theorem alignCarrier_at1155 (a : Carrier) (p : Point R) (pa : a.has p) :
    (alignCarrier1155 a p pa).to p=⟨a.rsq,0⟩ := by
  change (p.sub a.center).normSq-a.rsq=0 at pa
  apply point_ext_rc <;>
    simp only [alignCarrier1155,alignCircle,Point.dot,Point.cross,Point.normSq] at pa ⊢ <;> grind only

theorem alignCarrier_power1155 (a : Carrier) (p : Point R) (pa : a.has p) (q : Point R) :
    ((alignCarrier1155 a p pa).to q).normSq-a.rsq*a.rsq=a.rsq*(a.power q) := by
  let b := p.sub a.center
  have B : b.normSq=a.rsq := by
    change b.normSq-a.rsq=0 at pa
    grind only
  have V := norm_dot_cross1155 b (q.sub a.center)
  change (alignCircle b (q.sub a.center)).normSq-a.rsq*a.rsq=_
  rw [B] at V
  change a.rsq*(q.sub a.center).normSq=(alignCircle b (q.sub a.center)).normSq at V
  rw [←V]
  unfold Carrier.power circlePower
  grind only

#print axioms alignCarrier_power1155
end A359AllOrder
