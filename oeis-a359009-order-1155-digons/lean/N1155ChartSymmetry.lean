import N1155RotationIndex
import N1155ArrangementSymmetry

namespace N1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
open N235 (point_ext sm sm_norm cmul_assoc cmul_one_right cmul_one_left cpow_add cpow_norm)
open Lean.Grind Std IntCap AwgnCompletion A359Topology
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion

noncomputable def chart (a p : Point R) : Point R :=
  orient (frame a) (p.sub (centerA a))

theorem chart_back (a p : Point R) (h : (frame a).normSq≠0) :
    chart a (chartBack a p)=p := by
  unfold chart
  rw [cancel_chart]
  exact orient_unorient _ _ h

theorem back_chart (a p : Point R) (h : (frame a).normSq≠0) :
    chartBack a (chart a p)=p := by
  unfold chartBack chart
  rw [unorient_orient _ _ h]
  apply point_ext <;> grind [Point.sub,Point.add]

noncomputable def conjIf (f : Bool) (p : Point R) : Point R :=
  if f then PointConj p else p

noncomputable def physical (z : Point R) (f : Bool) (p : Point R) : Point R :=
  z.cmul (conjIf f p)
noncomputable def physicalInv (z : Point R) (f : Bool) (p : Point R) : Point R :=
  conjIf f ((PointConj z).cmul p)

theorem conj_if_twice (f : Bool) (p : Point R) :
    conjIf f (conjIf f p)=p := by cases f <;> simp [conjIf,conj_invol]

theorem conj_unit (z : Point R) (h : z.normSq=1) : (PointConj z).normSq=1 := by
  grind [PointConj,Point.normSq]

theorem conj_mul_of_unit (z : Point R) (h : z.normSq=1) :
    (PointConj z).cmul z=Point.one := by
  have e := mul_conj_of_unit (PointConj z) (conj_unit z h)
  rwa [conj_invol] at e

theorem phys_right_inv (z : Point R) (f : Bool) (u : z.normSq=1) (p : Point R) :
    physical z f (physicalInv z f p)=p := by
  unfold physical physicalInv
  rw [conj_if_twice,← cmul_assoc,mul_conj_of_unit z u,cmul_one_left]

theorem phys_left_inv (z : Point R) (f : Bool) (u : z.normSq=1) (p : Point R) :
    physicalInv z f (physical z f p)=p := by
  unfold physical physicalInv
  rw [← cmul_assoc,conj_mul_of_unit z u,cmul_one_left,conj_if_twice]

theorem conjugate_seq (x : Nat→Point R) (p : Point R) (h : SeqConvergesPoint x p) :
    SeqConvergesPoint (fun n=>PointConj (x n)) (PointConj p) :=
  ⟨h.1,limit_neg _ _ h.2⟩

theorem conjIf_seq (f : Bool) (x : Nat→Point R) (p : Point R) (h : SeqConvergesPoint x p) :
    SeqConvergesPoint (fun n=>conjIf f (x n)) (conjIf f p) := by
  cases f
  · exact h
  · exact conjugate_seq x p h

theorem cmul_seq_right (z : Point R) (x : Nat→Point R) (p : Point R)
    (h : SeqConvergesPoint x p) : SeqConvergesPoint (fun n=>z.cmul (x n)) (z.cmul p) :=
  N106.limits_cmul _ _ _ _ (limit_const z.x) (limit_const z.y) h.1 h.2

theorem physical_seq (z : Point R) (f : Bool) (x : Nat→Point R) (p : Point R)
    (h : SeqConvergesPoint x p) : SeqConvergesPoint (fun n=>physical z f (x n)) (physical z f p) :=
  cmul_seq_right z _ _ (conjIf_seq f x p h)

theorem physicalInv_seq (z : Point R) (f : Bool) (x : Nat→Point R) (p : Point R)
    (h : SeqConvergesPoint x p) : SeqConvergesPoint (fun n=>physicalInv z f (x n)) (physicalInv z f p) :=
  conjIf_seq f _ _ (cmul_seq_right (PointConj z) x p h)

theorem chart_seq (a : Point R) (x : Nat→Point R) (p : Point R)
    (h : SeqConvergesPoint x p) : SeqConvergesPoint (fun n=>chart a (x n)) (chart a p) := by
  let w := frame a
  let c := centerA a
  have x1 := limit_sub _ _ _ _ h.1 (limit_const c.x)
  have y1 := limit_sub _ _ _ _ h.2 (limit_const c.y)
  exact ⟨limit_add _ _ _ _ (limit_mul _ _ _ _ (limit_const w.x) x1)
                        (limit_mul _ _ _ _ (limit_const w.y) y1),
        limit_sub _ _ _ _ (limit_mul _ _ _ _ (limit_const w.x) y1)
                        (limit_mul _ _ _ _ (limit_const w.y) x1)⟩

noncomputable def chartHomeo (a z : Point R) (f : Bool)
    (hd : (frame a).normSq≠0) (u : z.normSq=1) : Homeo where
  to := fun p=>chart a (physical z f (chartBack a p))
  inv := fun p=>chart a (physicalInv z f (chartBack a p))
  ti := fun p=>by
    rw [back_chart a _ hd,phys_right_inv z f u,chart_back a p hd]
  it := fun p=>by
    rw [back_chart a _ hd,phys_left_inv z f u,chart_back a p hd]
  ct := fun x p h=>chart_seq a _ _ (physical_seq z f _ _ (chart_seq_cont a x p h))
  ci := fun x p h=>chart_seq a _ _ (physicalInv_seq z f _ _ (chart_seq_cont a x p h))

theorem cmul_sub (z a b : Point R) :
    z.cmul (a.sub b) = (z.cmul a).sub (z.cmul b) := by
  apply point_ext <;> grind [Point.cmul,Point.sub]

theorem cmul_add (z a b : Point R) :
    z.cmul (a.add b) = (z.cmul a).add (z.cmul b) := by
  apply point_ext <;> grind [Point.cmul,Point.add]

theorem cmul_norm (z a : Point R) :
    (z.cmul a).normSq=z.normSq*a.normSq := by
  grind [Point.cmul,Point.normSq]

theorem physical_add (z : Point R) (f : Bool) (p q : Point R) :
    physical z f (p.add q)=(physical z f p).add (physical z f q) := by
  cases f
  · exact cmul_add z p q
  · apply point_ext <;> grind [physical,conjIf,PointConj,Point.cmul,Point.add]

theorem physical_sub (z : Point R) (f : Bool) (p q : Point R) :
    physical z f (p.sub q)=(physical z f p).sub (physical z f q) := by
  cases f
  · exact cmul_sub z p q
  · apply point_ext <;> grind [physical,conjIf,PointConj,Point.cmul,Point.sub]

theorem physical_norm (z : Point R) (f : Bool) (p : Point R) (u : z.normSq=1) :
    (physical z f p).normSq=p.normSq := by
  unfold physical
  rw [cmul_norm,u]
  cases f
  · grind [conjIf]
  · grind [conjIf,PointConj,Point.normSq]

theorem physical_norm_delta (z : Point R) (f : Bool) (p q : Point R) (u : z.normSq=1) :
    ((physical z f p).sub (physical z f q)).normSq=(p.sub q).normSq := by
  rw [← physical_sub,physical_norm _ _ _ u]

theorem orient_sub (w p q : Point R) :
    orient w (p.sub q)=(orient w p).sub (orient w q) := by
  apply point_ext <;> grind [orient,Point.dot,Point.cross,Point.sub]

theorem chart_dist (a p q : Point R) :
    ((chart a p).sub (chart a q)).normSq=(frame a).normSq*(p.sub q).normSq := by
  unfold chart
  rw [← orient_sub,orient_norm]
  have e : (p.sub (centerA a)).sub (q.sub (centerA a))=p.sub q := by
    apply point_ext <;> grind [Point.sub]
  rw [e]

theorem chart_isometry (a z : Point R) (f : Bool) (hd : (frame a).normSq≠0)
    (u : z.normSq=1) (p q : Point R) :
    (((chartHomeo a z f hd u).to p).sub ((chartHomeo a z f hd u).to q)).normSq=
      (p.sub q).normSq := by
  change ((chart a (physical z f (chartBack a p))).sub
    (chart a (physical z f (chartBack a q)))).normSq=(p.sub q).normSq
  rw [chart_dist,physical_norm_delta _ _ _ _ u,← chart_dist]
  rw [chart_back a p hd,chart_back a q hd]

theorem chart_inv_isometry (a z : Point R) (f : Bool) (hd : (frame a).normSq≠0)
    (u : z.normSq=1) (p q : Point R) :
    (((chartHomeo a z f hd u).inv p).sub ((chartHomeo a z f hd u).inv q)).normSq=
      (p.sub q).normSq := by
  let H := chartHomeo a z f hd u
  have e := chart_isometry a z f hd u (H.inv p) (H.inv q)
  change ((H.to (H.inv p)).sub (H.to (H.inv q))).normSq=_ at e
  rw [H.ti,H.ti] at e
  exact e.symm

theorem isometry_bounded_image (T : Homeo)
    (h : ∀ p q,((T.to p).sub (T.to q)).normSq=(p.sub q).normSq)
    (C : PlaneSet) (hc : Bounded C) : Bounded (T.image C) := by
  obtain ⟨B,H⟩ := hc
  let o : Point R := ⟨0,0⟩
  let c := T.to o
  let M := 1+B*B+B*B
  let W := M+1+c.x*c.x+c.y*c.y
  refine ⟨W,fun p hp=>?_⟩
  let x := T.inv p
  obtain ⟨hx1,hx2,hy1,hy2⟩ := H x hp
  have B0 : 0≤B := by grind
  have sqbox (v : R) (l : -B≤v) (u : v≤B) : v*v≤B*B := by
    by_cases P : 0≤v
    · exact square_mono_nonneg v B P u
    · have c := square_mono_nonneg (-v) B (by grind) (by grind)
      grind
  have bx := sqbox x.x (by grind) (by grind)
  have byy := sqbox x.y (by grind) (by grind)
  have he := h x o
  change ((T.to (T.inv p)).sub c).normSq=(x.sub o).normSq at he
  rw [T.ti] at he
  unfold Point.normSq Point.sub at he; dsimp [o] at he
  have dx : (p.x-c.x)*(p.x-c.x)≤B*B+B*B := by
    have := zsq_nonneg (p.y-c.y);grind
  have dy : (p.y-c.y)*(p.y-c.y)≤B*B+B*B := by
    have := zsq_nonneg (p.x-c.x);grind
  have hbq (x m : R) (hm : 0≤m) (hq : x*x≤m) : - (m+1)<x ∧ x<m+1 := by
    have hM : 0<m+1 := by grind
    have hQ : m<(m+1)*(m+1) := by have := zsq_nonneg m;grind
    constructor
    · by_cases hh : -(m+1)<x
      · exact hh
      · have a := square_mono_nonneg (m+1) (-x) (by grind) (by grind)
        grind
    · by_cases hh : x<m+1
      · exact hh
      · have a := square_mono_nonneg (m+1) x (by grind) (by grind)
        grind
  have Qx := hbq _ _ (by have := zsq_nonneg B;grind) dx
  have Qy := hbq _ _ (by have := zsq_nonneg B;grind) dy
  have Cx := hbq c.x (c.x*c.x) (zsq_nonneg _) (by grind)
  have Cy := hbq c.y (c.y*c.y) (zsq_nonneg _) (by grind)
  have cx0 := zsq_nonneg c.x
  have cy0 := zsq_nonneg c.y
  dsimp [W,M];grind

#print axioms chartHomeo
#print axioms chart_isometry
#print axioms chart_inv_isometry
#print axioms isometry_bounded_image
end N1155
