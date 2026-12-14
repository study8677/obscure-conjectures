import CrescentComponent

namespace A359Topology
open IntCap Lean.Grind AwgnCompletion
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion

noncomputable def orient (w p : Point R) : Point R := ⟨w.dot p,w.cross p⟩
noncomputable def unorient (w v : Point R) : Point R :=
  ⟨(w.x*v.x-w.y*v.y)/w.normSq,(w.y*v.x+w.x*v.y)/w.normSq⟩

theorem orient_unorient (w v : Point R) (hd : w.normSq≠0) :
    orient w (unorient w v)=v := by
  cases v
  simp only [orient,unorient,Point.dot,Point.cross,Point.mk.injEq]
  rename_i vx vy
  have hx := Field.div_mul_cancel (x:=w.x*vx-w.y*vy) hd
  have hy := Field.div_mul_cancel (x:=w.y*vx+w.x*vy) hd
  constructor
  · have hi := Field.mul_inv_cancel hd
    unfold Point.normSq at *
    grind
  · have hi := Field.mul_inv_cancel hd
    unfold Point.normSq at *
    grind

theorem unorient_orient (w p : Point R) (hd : w.normSq≠0) :
    unorient w (orient w p)=p := by
  cases p
  simp only [orient,unorient,Point.dot,Point.cross,Point.mk.injEq]
  rename_i px py
  have hx := Field.div_mul_cancel (x:=w.x*(w.x*px+w.y*py)-w.y*(w.x*py-w.y*px)) hd
  have hy := Field.div_mul_cancel (x:=w.y*(w.x*px+w.y*py)+w.x*(w.x*py-w.y*px)) hd
  constructor
  · have hi := Field.mul_inv_cancel hd
    unfold Point.normSq at *
    grind
  · have hi := Field.mul_inv_cancel hd
    unfold Point.normSq at *
    grind

theorem orient_norm (w p : Point R) : (orient w p).normSq=w.normSq*p.normSq :=
  lagrange2 p w

theorem orient_distance (w p : Point R) :
    ((orient w p).x-w.normSq)*((orient w p).x-w.normSq)+(orient w p).y*(orient w p).y =
      w.normSq*(p.sub w).normSq := by
  have h := lagrange2 p w
  have g := square_difference p w
  unfold orient at *
  grind

theorem orient_inside_iff (w p : Point R) (r T : R) (hd : 0<w.normSq) :
    (⟨w.normSq,r,T⟩ : CapData).inside (orient w p) ↔
      p.normSq < r ∧ T < (p.sub w).normSq := by
  unfold CapData.inside CapData.small CapData.big
  have hn := orient_norm w p
  change (orient w p).x*(orient w p).x+(orient w p).y*(orient w p).y =
      w.normSq*p.normSq at hn
  rw [hn,orient_distance]
  have hD : 0≤w.normSq := by grind
  constructor
  · intro h
    constructor
    · by_cases q : p.normSq<r
      · exact q
      · have hh := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (a:=r) (b:=p.normSq) (by grind) hD
        grind
    · by_cases q : T<(p.sub w).normSq
      · exact q
      · have hh := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (a:=(p.sub w).normSq) (b:=T) (by grind) hD
        grind
  · intro h
    exact ⟨OrderedRing.mul_lt_mul_of_pos_left h.1 hd,
      OrderedRing.mul_lt_mul_of_pos_left h.2 hd⟩

theorem N106AuxCancel {p a b : R} (hp : 0<p) (e : p*a≤p*b) : a≤b := by
  by_cases h : a≤b
  · exact h
  · have q := AwgnFieldToolkit.mul_pos hp (show 0<a-b by grind)
    grind

theorem orient_closed_iff (w p : Point R) (r T : R) (hd : 0<w.normSq) :
    (⟨w.normSq,r,T⟩ : CapData).insideClosed (orient w p) ↔
      p.normSq ≤ r ∧ T ≤ (p.sub w).normSq := by
  unfold CapData.insideClosed CapData.small CapData.big
  have hn := orient_norm w p
  change (orient w p).x*(orient w p).x+(orient w p).y*(orient w p).y =
      w.normSq*p.normSq at hn
  rw [hn,orient_distance]
  constructor
  · intro h
    exact ⟨N106AuxCancel hd h.1,N106AuxCancel hd h.2⟩
  · intro h
    have hp : 0≤w.normSq := by grind
    exact ⟨OrderedRing.mul_le_mul_of_nonneg_left h.1 hp,
      OrderedRing.mul_le_mul_of_nonneg_left h.2 hp⟩

#print axioms orient_closed_iff
#print axioms orient_inside_iff
end A359Topology
