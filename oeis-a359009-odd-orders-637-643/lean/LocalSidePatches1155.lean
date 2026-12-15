import NearStraighten1155

namespace A359AllOrder
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology
local notation "R" => RatCompletion
local notation "O" => (⟨0,0⟩ : Point R)
set_option maxRecDepth 1000000
set_option maxHeartbeats 3500000

noncomputable def AffineHomeo.compose1155 (T U : AffineHomeo) : AffineHomeo where
  to := fun p=>T.to (U.to p)
  inv := fun p=>U.inv (T.inv p)
  ti := fun p=>by rw [U.ti,T.ti]
  it := fun p=>by rw [T.it,U.it]
  ct := fun x p h=>T.ct _ _ (U.ct x p h)
  ci := fun x p h=>U.ci _ _ (T.ci x p h)

def negativeRect1155 (u : R) : PlaneSet := fun z=>Near O z u ∧ z.x<0
def positiveRect1155 (u : R) : PlaneSet := fun z=>Near O z u ∧ 0<z.x

theorem negativeRectConn1155 (u : R) : Connected (negativeRect1155 u) := by
  apply connected_if_closed_under_mix
  intro a b ha hb t ht hu
  change Near O (mix a b t) u ∧ (mix a b t).x<0
  change Near O a u ∧ a.x<0 at ha
  change Near O b u ∧ b.x<0 at hb
  have ne := near_mix O a b u t ht hu ha.1 hb.1
  refine ⟨ne,?_⟩
  simp only [mix,scale,Point.add]
  by_cases eq : t=0
  · rw [eq];grind only
  · have K := mul_neg_of_pos_of_neg (show 0<t by grind only) hb.2
    have J := mul_nonneg (show 0≤1-t by grind only) (show 0≤ -a.x by grind only)
    grind only

theorem positiveRectConn1155 (u : R) : Connected (positiveRect1155 u) := by
  apply connected_if_closed_under_mix
  intro a b ha hb t ht hu
  change Near O (mix a b t) u ∧ 0<(mix a b t).x
  change Near O a u ∧ 0<a.x at ha
  change Near O b u ∧ 0<b.x at hb
  have ne := near_mix O a b u t ht hu ha.1 hb.1
  refine ⟨ne,?_⟩
  simp only [mix,scale,Point.add]
  by_cases eq : t=0
  · rw [eq];grind only
  · have K := mul_pos (show 0<t by grind only) hb.2
    have J := mul_nonneg (show 0≤1-t by grind only) (show 0≤a.x by grind only)
    grind only

theorem circle_local_connected_patches1155 (a : Carrier) (p : Point R) (ap : a.has p)
    (e : R) (ep : 0<e) :
    ∃ (L U : PlaneSet) (δ : R), 0<δ ∧ Connected L ∧ Connected U ∧
      (∀ z,L z→Near p z e ∧ a.power z<0) ∧
      (∀ z,U z→Near p z e ∧ 0<a.power z) ∧
      (∀ z,Near p z δ→a.power z<0→L z) ∧
      (∀ z,Near p z δ→0<a.power z→U z) := by
  let V := alignCarrier1155 a p ap
  let W := straightenCircle1155 a.rsq
  let T := V.symm.compose1155 W
  have E : T.to O=p := by
    change V.inv (W.to O)=p
    have a0 := alignCarrier_at1155 a p ap
    change V.to p=⟨a.rsq,0⟩ at a0
    rw [show W.to O=⟨a.rsq,0⟩ from straightenCircle_at1155 a.rsq a.positive,←a0,V.it]
  obtain ⟨u,up,N⟩ := plane_near_of_continuous1155 T.to T.ct O e ep
  let r := a.rsq
  obtain ⟨v,vp,vu,vr⟩ := radius_refine u (r/4) up (by dsimp [r];have := a.positive;grind only)
  have rv : 4*v≤r := by grind only
  have V0 : T.inv p=O := by rw [←E,T.it]
  obtain ⟨d,dp,D⟩ := plane_near_of_continuous1155 T.inv T.ci p v vp
  have er (x : Point R) (hx : Near O x v) :
      a.rsq*(a.power (T.to x))=x.x*(x.x+2*root (r*r-x.y*x.y)) ∧
      0<x.x+2*root (r*r-x.y*x.y) := by
    have B := alignCarrier_power1155 a p ap (T.to x)
    change (V.to (V.inv (W.to x))).normSq-a.rsq*a.rsq=_ at B
    rw [V.ti] at B
    have kl := straightenCircle_product1155 r a.positive v vp rv x hx
    exact ⟨B.symm.trans kl.1,kl.2⟩
  have N' (x : Point R) (hx : Near O x v) : Near p (T.to x) e := by
    rw [←E]
    exact N x (by unfold Near at *;grind only)
  refine ⟨T.image (negativeRect1155 v),T.image (positiveRect1155 v),d,dp,
    T.connected_image _ (negativeRectConn1155 v),T.connected_image _ (positiveRectConn1155 v),?_,?_,?_,?_⟩
  · intro z hz
    have P := er (T.inv z) hz.1
    have nz := N' (T.inv z) hz.1
    rw [T.ti] at P nz
    have X := mul_neg_of_neg_of_pos hz.2 P.2
    have A := a.positive
    refine ⟨nz,?_⟩
    by_cases k : a.power z<0
    · exact k
    · have F := mul_nonneg (show 0≤a.rsq by grind only) (show 0≤a.power z by grind only)
      grind only
  · intro z hz
    have P := er (T.inv z) hz.1
    have nz := N' (T.inv z) hz.1
    rw [T.ti] at P nz
    have X := mul_pos hz.2 P.2
    have A := a.positive
    refine ⟨nz,?_⟩
    by_cases k : 0<a.power z
    · exact k
    · have F := mul_nonpos_of_nonneg_of_nonpos (show 0≤a.rsq by grind only) (show a.power z≤0 by grind only)
      grind only
  · intro z hz sign
    have Q := D z hz
    rw [V0] at Q
    refine ⟨Q,?_⟩
    have P := er (T.inv z) Q
    rw [T.ti] at P
    have X := mul_neg_of_pos_of_neg a.positive sign
    by_cases j : (T.inv z).x<0
    · exact j
    · have F := mul_nonneg (show 0≤(T.inv z).x by grind only) (show 0≤(T.inv z).x+2*root (r*r-(T.inv z).y*(T.inv z).y) by grind only)
      grind only
  · intro z hz sign
    have Q := D z hz
    rw [V0] at Q
    refine ⟨Q,?_⟩
    have P := er (T.inv z) Q
    rw [T.ti] at P
    have X := mul_pos a.positive sign
    by_cases j : 0<(T.inv z).x
    · exact j
    · have F := mul_nonpos_of_nonpos_of_nonneg (show (T.inv z).x≤0 by grind only) (show 0≤(T.inv z).x+2*root (r*r-(T.inv z).y*(T.inv z).y) by grind only)
      grind only

#print axioms circle_local_connected_patches1155
end A359AllOrder
