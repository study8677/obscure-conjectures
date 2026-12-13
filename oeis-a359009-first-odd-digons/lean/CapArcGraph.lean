import CapConnected

namespace A359009.CapArcGraph
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords
open A359009.RadicalPower CapIntervalConnected CapLocalContinuity CapConnected CapSquareRoot CapAlgebra CapCorners
open Field.IsOrdered

abbrev F := Completion
abbrev Pt := ComplexPair F

def Graph (S W : Pt) (h k d : F) (p : Pt) : Prop :=
  h<coordX S W p ∧
    (coordX S W p+k)*(coordX S W p+k)+coordY S W p*coordY S W p=d

theorem frame_injective_at (S W a b : Pt) (N : 0<norm W)
    (X : coordX S W a=coordX S W b) (Y : coordY S W a=coordY S W b) : a=b := by
  have E : a-b=(a-S)-(b-S) := by grind
  have G : dot (a-b) W=0 := by
    rw [E,dot_sub]
    change coordX S W a-coordX S W b=0
    grind
  have H : dot (a-b) (quarter W)=0 := by
    rw [E,dot_sub]
    change coordY S W a-coordY S W b=0
    grind
  have J := projection_identity (a-b) W
  rw [G,H] at J
  by_cases Q : a=b
  · exact Q
  · have T : norm (a-b)>0 := norm_pos_of_ne_zero _ (by intro K; exact Q (by grind))
    have P := mul_pos N T
    grind

theorem frame_eq_point (S W p : Pt) (N : 0<norm W) :
    frame S W (coordX S W p) (coordY S W p)=p := by
  obtain ⟨A,B⟩ := frame_coords S W (coordX S W p) (coordY S W p) N
  exact frame_injective_at S W _ _ N A B

theorem sq_gt {a b : F} (A : 0≤a) (H : a<b) : a*a<b*b := by
  have Q : 0<(b-a)*(b+a) := mul_pos (by grind) (by grind)
  grind

theorem graph_y_bound (S W p : Pt) (k h d z : F) (H : 0<h+k) (Z : 0<z)
    (D : (h+k)*(h+k)+z*z=d) (P : Graph S W h k d p) :
    Close z (coordY S W p) := by
  obtain ⟨X,Y⟩ := P
  have T := sq_gt (Std.le_of_lt H) (show h+k<coordX S W p+k by grind)
  have G : coordY S W p*coordY S W p<z*z := by grind
  unfold Close
  constructor
  · by_cases L : -z<coordY S W p
    · exact L
    · have B : 0≤(-coordY S W p-z)*(-coordY S W p+z) := mul_nonneg (by grind) (by grind)
      grind
  · by_cases L : coordY S W p<z
    · exact L
    · have B : 0≤(coordY S W p-z)*(coordY S W p+z) := mul_nonneg (by grind) (by grind)
      grind

theorem graph_y_exists (S W : Pt) (k h d z : F) (N : 0<norm W)
    (H : 0<h+k) (_Z : 0<z) (D : (h+k)*(h+k)+z*z=d)
    (v : F) (V : Close z v) : ∃ p : Pt, Graph S W h k d p ∧ coordY S W p=v := by
  unfold Close at V
  have G : 0<(z-v)*(z+v) := mul_pos (by grind) (by grind)
  have Y : 0<d-v*v := by
    have T := mul_pos H H
    grind
  obtain ⟨q,q0,E⟩ := sqrt_positive_completion _ Y
  have K : h+k<q := by
    by_cases B : h+k<q
    · exact B
    · have X : 0≤(h+k-q)*(h+k+q) := mul_nonneg (by grind) (by grind)
      grind
  obtain ⟨A,B⟩ := frame_coords S W (q-k) v N
  refine ⟨frame S W (q-k) v,⟨?_,?_⟩,B⟩
  · rw [A]; grind
  · rw [A,B]; grind

theorem graph_y_unique (S W p q : Pt) (k h d : F) (N : 0<norm W)
    (H : 0<h+k) (P : Graph S W h k d p) (Q : Graph S W h k d q)
    (E : coordY S W p=coordY S W q) : p=q := by
  obtain ⟨p0,P⟩ := P
  obtain ⟨q0,Q⟩ := Q
  have T : 0<coordX S W p+k+(coordX S W q+k) := by grind
  have Z : (coordX S W p-coordX S W q)*(coordX S W p+k+(coordX S W q+k))=0 := by grind
  have X : coordX S W p=coordX S W q := by grind
  exact frame_injective_at S W p q N X E

theorem frame_near (S W : Pt) (x y e : F) (E : 0<e) :
    ∃ δ : F,0<δ∧∀ x' y' : F,Close δ (x'-x)→Close δ (y'-y)→
      Near e (frame S W x y) (frame S W x' y') := by
  let a := (norm W)⁻¹*W.re
  let b := (norm W)⁻¹*W.im
  let K := mag a+mag b+1
  have A := mag_spec a
  have B := mag_spec b
  have K0 : 0<K := by unfold K; grind
  obtain ⟨δ,δ0,_,L⟩ := small_parameter e (K+K) E (by grind)
  refine ⟨δ,δ0,?_⟩
  intro u v U V
  have a1 : -K≤a∧a≤K := by unfold K; grind
  have b1 : -K≤b∧b≤K := by unfold K; grind
  have b2 : -K≤-b∧-b≤K := by unfold K; grind
  have X := close_sum (close_times δ0 K0 U a1) (close_times δ0 K0 V b2)
  have Y := close_sum (close_times δ0 K0 U b1) (close_times δ0 K0 V a1)
  have W' : δ*K+δ*K≤e := by grind
  refine ⟨?_,?_⟩
  · have G : (frame S W u v).re-(frame S W x y).re=(u-x)*a+(v-y)*(-b) := by
      simp only [frame,re_add,real_mul,quarter]
      unfold a b
      grind
    rw [G]
    exact close_mono W' X
  · have G : (frame S W u v).im-(frame S W x y).im=(u-x)*b+(v-y)*a := by
      simp only [frame,im_add,real_mul,quarter]
      unfold a b
      grind
    rw [G]
    exact close_mono W' Y

theorem graph_near (S W p : Pt) (k h d z e : F) (N : 0<norm W)
    (H : 0<h+k) (Z : 0<z) (D : (h+k)*(h+k)+z*z=d) (P : Graph S W h k d p) (E : 0<e) :
    ∃ δ : F,0<δ∧∀ q,Graph S W h k d q→Close δ (coordY S W q-coordY S W p)→Near e p q := by
  classical
  obtain ⟨b,b0,B⟩ := frame_near S W (coordX S W p) (coordY S W p) e E
  let K := 2*(h+k)
  have K0 : 0<K := by unfold K; grind
  obtain ⟨a,a0,_,L⟩ := small_parameter (b*K) (2*z) (mul_pos b0 K0) (by grind)
  let δ := if a≤b then a else b
  have δ0 : 0<δ := by unfold δ; split <;> grind
  refine ⟨δ,δ0,?_⟩
  intro q Q G
  have U := graph_y_bound S W p k h d z H Z D P
  have V := graph_y_bound S W q k h d z H Z D Q
  have C := close_times a0 (show 0<2*z by grind)
    (close_mono (show δ≤a by unfold δ; split <;> grind) G)
    (show -(2*z)≤ -(coordY S W q+coordY S W p) ∧
      -(coordY S W q+coordY S W p)≤2*z by unfold Close at U V; grind)
  let v := coordX S W q-coordX S W p
  let m := coordX S W q+k+(coordX S W p+k)
  have X : v*m=(coordY S W q-coordY S W p)*(-(coordY S W q+coordY S W p)) := by
    have A := P.2
    have B := Q.2
    unfold v m
    grind
  rw [←X] at C
  have U : K≤m := by
    have A := P.1
    have B := Q.1
    unfold K m
    grind
  have M : 0<m := Std.lt_of_lt_of_le K0 U
  have Bound : Close b v := by
    unfold Close at C ⊢
    have R := mul_le_mul_of_nonneg_left U (Std.le_of_lt b0)
    constructor
    · by_cases J : -b<v
      · exact J
      · have A := mul_le_mul_of_nonneg_right (show v≤ -b by grind) (Std.le_of_lt M)
        grind
    · by_cases J : v<b
      · exact J
      · have A := mul_le_mul_of_nonneg_right (show b≤v by grind) (Std.le_of_lt M)
        grind
  have NN := B (coordX S W q) (coordY S W q) Bound
    (close_mono (show δ≤b by unfold δ; split <;> grind) G)
  rw [frame_eq_point S W p N, frame_eq_point S W q N] at NN
  exact NN

end A359009.CapArcGraph
