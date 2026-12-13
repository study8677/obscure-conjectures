import CapIntervalConnected
import CapBoundaryAlgebra

namespace A359009.CapLocalContinuity
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier UnlabelledChords SupportGeometry
open CapIntervalConnected CapAlgebra A359009.RadicalPower
open Field.IsOrdered

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
abbrev Pt (R : Type) := ComplexPair R

def Near (e : R) (p q : Pt R) : Prop := Close e (q.re-p.re)∧Close e (q.im-p.im)

noncomputable def mag (a : R) : R := by
  classical
  exact if a<0 then -a else a

theorem mag_spec (a : R) : 0≤mag a∧-mag a≤a∧a≤mag a := by
  unfold mag
  split <;> grind

theorem close_mono {d e u : R} (D : d≤e) (H : Close d u) : Close e u := by
  unfold Close at *
  grind

theorem close_sum {a b x y : R} (H : Close a x) (I : Close b y) : Close (a+b) (x+y) := by
  unfold Close at *
  grind

theorem close_times {a k d : R} (D : 0<d) (K : 0<k) (H : Close d a)
    {u : R} (U : -k≤u∧u≤k) : Close (d*k) (a*u) := by
  have J (x y : R) (C : Close d x) (L : 0<y) (M : y≤k) : Close (d*k) (x*y) := by
    unfold Close at C ⊢
    have B := mul_lt_mul_of_pos_right C.1 L
    have T := mul_lt_mul_of_pos_right C.2 L
    have V := mul_le_mul_of_nonneg_left M (Std.le_of_lt D)
    exact ⟨by grind,by grind⟩
  by_cases E : u=0
  · subst u
    have P := mul_pos D K
    unfold Close
    grind
  by_cases E' : 0<u
  · exact J a u H E' U.2
  · have P : Close d (-a) := by unfold Close at *; grind
    have W := J (-a) (-u) P (by grind) (by grind)
    have E : (-a)*(-u)=a*u := by grind
    rwa [E] at W

theorem small_parameter (ε k : R) (E : 0<ε) (K : 0<k) :
    ∃ d : R,0<d∧d≤1∧d*k<ε := by
  let q := ε*(2*k)⁻¹
  have B : 0<2*k := mul_pos (by grind) K
  have Q : 0<q := mul_pos E (inv_pos_iff.mpr B)
  have U : (2*k)*(2*k)⁻¹=1 := Field.mul_inv_cancel (by grind)
  have W : (2*q)*k=ε := by unfold q; grind
  by_cases A : q≤1
  · exact ⟨q,Q,A,by have := mul_pos Q K; grind⟩
  · have T := mul_lt_mul_of_pos_right (show (1:R)<q by grind) K
    exact ⟨1,by grind,Std.le_refl _,by have := mul_pos Q K; grind⟩

theorem near_symm {ε : R} {p q : Pt R} (H : Near ε p q) : Near ε q p := by
  unfold Near Close at *
  grind

theorem near_affine (x y : Pt R) (t ε : R) (E : 0<ε) :
    ∃ d : R,0<d∧∀ v : R,Close d (v-t)→Near ε (affine t x y) (affine v x y) := by
  let k := mag (y.re-x.re)+mag (y.im-x.im)+1
  obtain ⟨d,D,_,W⟩ := small_parameter ε k E (by unfold k; have := mag_spec (y.re-x.re); have := mag_spec (y.im-x.im); grind)
  refine ⟨d,D,?_⟩
  intro v V
  have A := mag_spec (y.re-x.re)
  have B := mag_spec (y.im-x.im)
  have P : 0<k := by unfold k; grind
  have R : Close (d*k) ((v-t)*(y.re-x.re)) := close_times D P V (by unfold k; grind)
  have I : Close (d*k) ((v-t)*(y.im-x.im)) := close_times D P V (by unfold k; grind)
  have rx : (affine v x y).re-(affine t x y).re=(v-t)*(y.re-x.re) := by
    simp only [affine,re_add,real_mul]
    grind
  have iy : (affine v x y).im-(affine t x y).im=(v-t)*(y.im-x.im) := by
    simp only [affine,im_add,real_mul]
    grind
  exact ⟨rx.symm ▸ close_mono (Std.le_of_lt W) R,iy.symm ▸ close_mono (Std.le_of_lt W) I⟩

theorem local_residual (a b p : Pt R) (ε : R) (E : 0<ε) :
    ∃ d : R,0<d∧∀ q : Pt R,Near d p q→Close ε (residual a b q-residual a b p) := by
  let C := a+b
  let k := (2*mag (p.re-C.re)+1)+(2*mag (p.im-C.im)+1)
  have R := mag_spec (p.re-C.re)
  have I := mag_spec (p.im-C.im)
  have K : 0<k := by unfold k; grind
  obtain ⟨d,D,D1,L⟩ := small_parameter ε k E K
  refine ⟨d,D,?_⟩
  intro q Q
  have Q1 := Q.1
  have Q2 := Q.2
  unfold Close at Q1 Q2
  have k1 : 0<2*mag (p.re-C.re)+1 := by grind
  have k2 : 0<2*mag (p.im-C.im)+1 := by grind
  have A : Close (d*(2*mag (p.re-C.re)+1)) ((q.re-p.re)*(q.re+p.re-2*C.re)) :=
    close_times D k1 Q.1 (by grind)
  have B : Close (d*(2*mag (p.im-C.im)+1)) ((q.im-p.im)*(q.im+p.im-2*C.im)) :=
    close_times D k2 Q.2 (by grind)
  have M := close_sum A B
  have G : d*(2*mag (p.re-C.re)+1)+d*(2*mag (p.im-C.im)+1)=d*k := by unfold k; grind
  rw [G] at M
  have f : residual a b q-residual a b p=
      (q.re-p.re)*(q.re+p.re-2*C.re)+(q.im-p.im)*(q.im+p.im-2*C.im) := by
    rw [power_identity,power_identity]
    change norm (q-C)-norm (b-a)-(norm (p-C)-norm (b-a))=_
    unfold norm OrderedCircle.normSq
    simp only [re_sub,im_sub]
    grind
  rw [f]
  exact close_mono (Std.le_of_lt L) M

end A359009.CapLocalContinuity
