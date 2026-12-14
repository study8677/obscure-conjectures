import N1155PrimitiveRealVertex
import CrescentSlices
import N1155ChartNumeric

namespace N1155
open N235 (sm sm_add sm_sub sm_norm)
open Lean.Grind
open Lean.Grind.OrderedRing
open IntCap AwgnCompletion A359Topology
attribute [local instance] Ring.intCast
local notation "R" => RatCompletion

theorem castLT (a b : Int) (h : a<b) : (a:R)<(b:R) := by
  have z : 0<((b-a : Int):R) := pos_intCast_of_pos _ (by omega)
  rw [Ring.intCast_sub] at z
  grind

theorem cancel_positive_lt {p a b : R} (hp : 0<p) (h : p*a<p*b) : a<b := by
  by_cases q : a<b
  · exact q
  · have z := mul_le_mul_of_nonneg_left (show b≤a by grind) (show 0≤p by grind)
    grind

section HighMeasures
open Lean.Grind.OrderedRing
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
  [Std.LawfulOrderLT F] [OrderedRing F]
theorem high_measures (p : Nat → Point F)
    (H : ∀ k<1155, Covers (highTable k) (sm (seedScale:F) (p k))) :
    let A := (p 0).add (p 22)
    let B := (p 214).add (p 1153)
    let w := B.sub A
    let D := w.normSq
    let Q := ((p 0).sub (p 22)).normSq
    let T := ((p 214).sub (p 1153)).normSq
    Contains capD ((scaleH2:F)*D) ∧
    Contains capRSmall ((scaleH2:F)*Q) ∧
    Contains capRLarge ((scaleH2:F)*T) := by
  have p0 := H 0 (by decide)
  have p22 := H 22 (by decide)
  have p214 := H 214 (by decide)
  have p1153 := H 1153 (by decide)
  have a := V.add_sound p0 p22
  have b := V.add_sound p214 p1153
  have d := V.normSq_sound (V.sub_sound b a)
  have r := V.normSq_sound (V.sub_sound p0 p22)
  have t := V.normSq_sound (V.sub_sound p214 p1153)
  rw [sm_add,sm_add,sm_sub,sm_norm] at d
  rw [sm_sub,sm_norm] at r t
  have hs : (scaleH2:F)=(seedScale:F)*(seedScale:F) := by rw [scaleH2,Ring.intCast_mul]
  rw [← hs] at d r t
  exact ⟨d,r,t⟩

theorem sub_sub_sub (z a b : Point F) : (z.sub a).sub (b.sub a) = z.sub b := by
  cases z
  cases a
  cases b
  simp only [Point.sub, Point.mk.injEq]
  grind

end HighMeasures

noncomputable def centerA (a : Point R) : Point R := (a.cpow 0).add (a.cpow 22)
noncomputable def centerB (a : Point R) : Point R := (a.cpow 214).add (a.cpow 1153)
noncomputable def frame (a : Point R) : Point R := (centerB a).sub (centerA a)
noncomputable def data (a : Point R) : CapData :=
  ⟨(frame a).normSq,((a.cpow 0).sub (a.cpow 22)).normSq,
    ((a.cpow 214).sub (a.cpow 1153)).normSq⟩

set_option maxRecDepth 50000 in
theorem data_admissible (a : Point R)
    (H : Covers seedBox (a.scalePow (seedScale:R))) : Admissible (data a) := by
  let c := data a
  let S : R := (scaleH2:R)
  have s0 : 0<S := pos_intCast_of_pos _ (by decide)
  have s2 : 0<S*S := mul_pos s0 s0
  obtain ⟨d,r,t⟩ := high_measures a.cpow (fun k hk => rootHighFromSeed a H k (by omega))
  change Contains capD (S*c.d) at d
  change Contains capRSmall (S*c.r) at r
  change Contains capRLarge (S*c.Rbig) at t
  have b := castLT 0 _ highPositive.1
  rw [Ring.intCast_zero] at b
  have d0 : 0<c.d := cancel_positive_lt s0 (by have := d.1;grind)
  let E := c.d+c.r-c.Rbig
  have ee := I.sub_sound (I.add_sound d r) t
  have e : Contains capE (S*E) := by
    have eq : S*E=(S*c.d+S*c.r)-S*c.Rbig := by dsimp [E];grind
    rwa [eq]
  have eb := castLT _ 0 highPositive.2.2.2.2
  rw [Ring.intCast_zero] at eb
  have e0 : E<0 := cancel_positive_lt s0 (by have := e.2;grind)
  have uEq := cap_u_id c
  have u0 : c.u<0 := by dsimp [E] at e0;grind
  have Er := I.sq_sound e
  have Md := I.mul_sound d r
  have hh := crossingCheck
  have gg := castLT _ _ hh
  simp only [Ring.intCast_mul] at gg
  have h4 : ((4:Int):R)=(4:R) := Ring.intCast_ofNat 4
  rw [h4] at gg
  have q1 := Er.2
  have q2 := Md.1
  change (capM2.lo:R) ≤ (S*c.d)*(S*c.r) at q2
  have goal : E*E < 4*c.d*c.r := by
    apply cancel_positive_lt s2
    have h4m := mul_le_mul_of_nonneg_left q2 (show (0:R)≤4 by grind)
    grind
  have upow : c.u*c.u < c.d*c.r := by
    apply cancel_positive_lt (p:=(4:R)) (by grind)
    change 2*c.u=E at uEq
    grind
  exact ⟨d0,u0,by unfold CapData.h2 CapData.small;grind⟩

theorem actual_parameter_without_assumptions :
    ∃ t : R, (lowerT:R)≤t ∧ t≤(upperT:R) ∧
      let a := steer (denomT:R) t
      a.normSq=1 ∧ a.cpow 1155=Point.one ∧
      (∀ k, 0<k → k<1155 → a.cpow k≠Point.one) ∧ Admissible (data a) := by
  obtain ⟨t,l,u,n,o,p⟩ := primitive_regular_witness
  have H := seedBox_from_parameter t l u
  exact ⟨t,l,u,n,o,p,data_admissible _ H⟩

#print axioms data_admissible
#print axioms actual_parameter_without_assumptions
end N1155
