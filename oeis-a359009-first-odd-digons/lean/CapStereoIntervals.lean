import CircularArcConnected
import CapInsideComponentUnique

namespace A359009.CapStereoIntervals
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open Field.IsOrdered A359009.RadicalPower CapAlgebra CapConnected CapIntervalConnected CapLocalContinuity CircularStereographic CircularArcConnected

abbrev F := Completion
abbrev Pt := ComplexPair F

def ParamArc (c u : Pt) (W : F→Prop) (p : Pt) := ∃ t,W t∧point c u t=p

def ConvexParameter (W : F→Prop) :=
  ∀ a b, W a→W b→∀ t, Unit t→W ((1-t)*a+t*b)

theorem param_connected (c u : Pt) (N : 0<norm u) (W : F→Prop) (B : ConvexParameter W) :
    Connected (ParamArc c u W) := by
  intro A C oA oC cover disj p q P Q Ap Cq
  obtain ⟨a,A',rfl⟩ := P
  obtain ⟨b,B',rfl⟩ := Q
  let f := fun x : F=>point c u ((1-x)*a+x*b)
  have Support (x : F) (X : Unit x) : ParamArc c u W (f x) :=
    ⟨_,B a b A' B' x X,rfl⟩
  have pull (V : Pt→Prop) (H : OpenIn (ParamArc c u W) V) : Open01 (fun s=>V (f s)) := by
    intro s S Q
    obtain ⟨e,E,L⟩ := H _ (Support s S) Q
    obtain ⟨δ,D,Y⟩ := stereo_cont c u N ((1-s)*a+s*b) e E
    let K := mag (b-a)+1
    have T := mag_spec (b-a)
    have K0 : 0<K := by unfold K; grind
    obtain ⟨d,d0,_,Z⟩ := small_parameter δ K D K0
    refine ⟨d,d0,?_⟩
    intro w W' J
    apply L _ (Support w W')
    apply Y
    have E : (1-w)*a+w*b-((1-s)*a+s*b)=(w-s)*(b-a) := by grind
    rw [E]
    exact close_mono (Std.le_of_lt Z) (close_times d0 K0 J (by unfold K; grind))
  have f0 : f 0=point c u a := by
    unfold f
    have T : (1-(0:F))*a+0*b=a := by grind
    rw [T]
  have f1 : f 1=point c u b := by
    unfold f
    have T : (1-(1:F))*a+1*b=b := by grind
    rw [T]
  exact interval01_connected _ _ (pull A oA) (pull C oC)
    (fun x X=>cover _ (Support x X)) (fun x X=>disj _ (Support x X))
    (f0.symm ▸ Ap) (f1.symm ▸ Cq)

theorem endpoint_left (c u : Pt) (N : 0<norm u) (W : F→Prop) (a b : F)
    (A : a<b) (H : ∀ t,a<t→t<b→W t) :
    Closure (ParamArc c u W) (point c u a) := by
  classical
  intro e E
  obtain ⟨δ,D,G⟩ := stereo_cont c u N a e E
  let d := if δ≤b-a then δ/2 else (b-a)/2
  have z : 0<d := by unfold d; split <;> grind
  have w : d<δ := by unfold d; split <;> grind
  have v : d<b-a := by unfold d; split <;> grind
  have X : Close δ (a+d-a) := by unfold Close; grind
  exact ⟨point c u (a+d),⟨a+d,H _ (by grind) (by grind),rfl⟩,G _ X⟩

theorem endpoint_right (c u : Pt) (N : 0<norm u) (W : F→Prop) (a b : F)
    (A : a<b) (H : ∀ t,a<t→t<b→W t) :
    Closure (ParamArc c u W) (point c u b) := by
  classical
  intro e E
  obtain ⟨δ,D,G⟩ := stereo_cont c u N b e E
  let d := if δ≤b-a then δ/2 else (b-a)/2
  have z : 0<d := by unfold d; split <;> grind
  have w : d<δ := by unfold d; split <;> grind
  have v : d<b-a := by unfold d; split <;> grind
  have X : Close δ (b-d-b) := by unfold Close; grind
  exact ⟨point c u (b-d),⟨b-d,H _ (by grind) (by grind),rfl⟩,G _ X⟩

theorem pole_approx (c u : Pt) (e : F) (E : 0<e) :
    ∃ K : F,0<K∧∀ t,(K<t∨t< -K)→Near e (c+u) (point c u t) := by
  classical
  let B := mag u.re+mag u.im+1
  have Fr := mag_spec u.re
  have Fi := mag_spec u.im
  have Pos : 0<B := by unfold B; grind
  let δ := e*(2*B)⁻¹
  have K0 : 0<2*B := by grind
  have d0 : 0<δ := mul_pos E (inv_pos_iff.mpr K0)
  have inv : (2*B)*(2*B)⁻¹=1 := Field.mul_inv_cancel (by grind)
  have del : δ*B+δ*B=e := by unfold δ; grind
  let K := 1+2*δ⁻¹
  have Ki : 0<δ⁻¹ := inv_pos_iff.mpr d0
  have Kin : δ*δ⁻¹=1 := Field.mul_inv_cancel (by grind)
  have Bk : 0<K := by unfold K; grind
  refine ⟨K,Bk,?_⟩
  intro t T
  let b := if t<0 then -t else t
  have BT : K<b := by unfold b; split <;> rcases T with T|T <;> grind
  have b0 : 0<b := by grind
  have bs : b*b=t*t := by unfold b; split <;> grind
  have Bt : -b≤t∧t≤b := by unfold b; split <;> grind
  have b1 : 1<b := by unfold K at BT; grind
  have dB : 2<δ*b := by
    have J : (1+2*δ⁻¹)*δ<b*δ := mul_lt_mul_of_pos_right BT d0
    grind
  have dB2 : 2*b<δ*denom t := by
    have J := mul_lt_mul_of_pos_right dB b0
    have Eq : δ*denom t=δ+(δ*b)*b := by unfold denom; rw [←bs]; grind
    rw [Eq]
    exact Std.lt_of_lt_of_le J (by grind)
  have dB3 : 2<δ*denom t := by
    have J := mul_lt_mul_of_pos_right b1 (show (0:F)<2 by grind)
    grind
  have dt := denom_pos t
  have C : Close δ (coefficient t-1) := by
    have eq := coeff_eq t
    unfold Close
    constructor
    · by_cases J : -δ<coefficient t-1
      · exact J
      · have Q := mul_le_mul_of_nonneg_right (show coefficient t-1≤ -δ by grind) (Std.le_of_lt dt)
        grind
    · by_cases J : coefficient t-1<δ
      · exact J
      · have Q := mul_le_mul_of_nonneg_right (show δ≤coefficient t-1 by grind) (Std.le_of_lt dt)
        grind
  have S : Close δ (perpendicular t) := by
    have eq := perp_eq t
    unfold Close
    constructor
    · by_cases J : -δ<perpendicular t
      · exact J
      · have Q := mul_le_mul_of_nonneg_right (show perpendicular t≤ -δ by grind) (Std.le_of_lt dt)
        grind
    · by_cases J : perpendicular t<δ
      · exact J
      · have Q := mul_le_mul_of_nonneg_right (show δ≤perpendicular t by grind) (Std.le_of_lt dt)
        grind
  have X := close_sum (close_times d0 Pos C (show -B≤u.re∧u.re≤B by unfold B; grind))
    (close_times d0 Pos S (show -B≤ -u.im∧-u.im≤B by unfold B; grind))
  have Y := close_sum (close_times d0 Pos C (show -B≤u.im∧u.im≤B by unfold B; grind))
    (close_times d0 Pos S (show -B≤u.re∧u.re≤B by unfold B; grind))
  rw [del] at X Y
  constructor
  · have J : (point c u t).re-(c+u).re=(coefficient t-1)*u.re+perpendicular t*(-u.im) := by
      unfold point
      simp only [re_add,real_mul,quarter]
      grind
    rwa [J]
  · have J : (point c u t).im-(c+u).im=(coefficient t-1)*u.im+perpendicular t*u.re := by
      unfold point
      simp only [im_add,real_mul,quarter]
      grind
    rwa [J]

end A359009.CapStereoIntervals
