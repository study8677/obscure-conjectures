import Lean
import AnchorIntersections
import RadicalPower

namespace A359009.OrderedGridSigns

open Lean.Grind Std A401089 ComplexPair SupportFourier SupportGeometry UnlabelledChords
open A359009.RadicalPower OrderedRing

attribute [local instance] Ring.intCast Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem quarter_re (z : ComplexPair R) : (quarter z).re= -z.im := rfl

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem quarter_im (z : ComplexPair R) : (quarter z).im=z.re := rfl

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem det_scaled_quarters (a b : ComplexPair R) (s t : R) :
    det (real s*quarter a) (real t*quarter b) = (s*t)*det a b := by
  simp only [det,real_mul,quarter_re,quarter_im]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem doubling_difference (z : ComplexPair R) (hz : norm z=1) :
    z*z-1=real (2*z.im)*quarter z := by
  have ht : z.re*z.re+z.im*z.im=1 := hz
  apply ext
  · simp only [re_sub,re_mul,real_mul,quarter_re]
    change z.re*z.re-z.im*z.im-1=(2*z.im)*(-z.im)
    grind
  · simp only [im_sub,im_mul,real_mul,quarter_im]
    change z.re*z.im+z.im*z.re-0=(2*z.im)*z.re
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem det_of_unit_pair (a b : ComplexPair R) :
    det a b = (conj a*b).im := by
  simp only [det,im_mul,re_conj,im_conj]
  grind

theorem grid_det_positive (P : Int → R × R) (n j k : Int)
    (h0 : P 0=(1,0)) (ha : ∀ e f, P (e+f)=OrderedCircle.cmul (P e) (P f))
    (hu : ∀ e, OrderedCircle.normSq (P e).1 (P e).2=1)
    (hp : ∀ e, 0<e → e<2*n → 0<(P e).2)
    (j0 : 0<j) (jk : j<k) (kn : k<2*n) :
    0<det (circleZ P j-1) (circleZ P k-1) := by
  let p (x : Int) := ofPair (P x)
  have H (e : Int) : circleZ P e=p e*p e := by
    unfold circleZ p
    rw [ha,ofPair_mul]
  have U (e : Int) : norm (p e)=1 := hu e
  have G : det (p j) (p k)=(P (k-j)).2 := by
    rw [det_of_unit_pair]
    unfold p
    have hc : conj (ofPair (P j))=ofPair (P (-j)) := by
      rw [OrderedCircle.unit_phase_conj P h0 ha hu]; rfl
    rw [hc,← ofPair_mul,← ha,show -j+k=k-j by omega]
    rfl
  rw [H j,H k,doubling_difference _ (U j),doubling_difference _ (U k),det_scaled_quarters,G]
  have J : 0<(p j).im := hp j j0 (by omega)
  have K : 0<(p k).im := hp k (by omega) kn
  have B : 0<(P (k-j)).2 := hp _ (by omega) (by omega)
  have J' : 0<2*(p j).im := by grind
  have K' : 0<2*(p k).im := by grind
  exact mul_pos (mul_pos J' K') B

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem det_swap (a b : ComplexPair R) : det a b= -det b a := by unfold det; grind

end A359009.OrderedGridSigns

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    unless env.isImportedConst name do
      if let .axiomInfo _ := info then throwError "unexpected custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
