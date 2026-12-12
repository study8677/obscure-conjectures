import EquilateralFrame
import OrderedChordPairs
import UnlabelledChords

namespace A238822.TriangleGeometry

open Lean.Grind Std A401089 A401089.ComplexPair
open A401089.SupportGeometry A401089.SupportFourier A401089.UnlabelledChords
open A238822.EquilateralFrame
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

structure Phase (R : Type) [Field R] [LE R] [LT R] (n : Int) where
  point : Int → R × R
  zero : point 0 = (1,0)
  antipode : point (6*n)=(-1,0)
  add : ∀ a b, point (a+b)=OrderedCircle.cmul (point a) (point b)
  unit : ∀ a, OrderedCircle.normSq (point a).1 (point a).2=1
  positive : ∀ i, 0<i → i<6*n → 0<(point i).2

variable {n : Int}

def phaseZ (P : Phase R n) (i : Int) : ComplexPair R := circleZ P.point i

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem phaseZ_unit (P : Phase R n) (i : Int) : norm (phaseZ P i) = 1 :=
  P.unit _

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem phaseZ_period (P : Phase R n) (i : Int) :
    phaseZ P (i+6*n) = phaseZ P i := by
  have hz : P.point (3*n+(3*n))=(-1,0) := by
    rw [show 3*n+(3*n)=6*n by omega]; exact P.antipode
  change circleZ P.point (i+6*n)=circleZ P.point i
  rw [show i+6*n=i+2*(3*n) by omega]
  exact full_turn_circleZ P.point (3*n) i hz P.add

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem phaseZ_add (P : Phase R n) (i j : Int) :
    phaseZ P (i+j) = phaseZ P i * phaseZ P j :=
  circleZ_add P.point P.add i j

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem phaseZ_conj (P : Phase R n) (i : Int) :
    conj (phaseZ P i)=phaseZ P (-i) :=
  circleZ_conj P.point P.zero P.add P.unit i

theorem thirds (P : Phase R n) (hn : 0<n) :
    ∃ b : R, 0<b ∧ (2*b)*(2*b)=3 ∧
      phaseZ P (2*n)=unit₁ b ∧ phaseZ P (-2*n)=unit₂ b := by
  let z := phaseZ P (2*n)
  have hb : 0<z.im := P.positive _ (by omega) (by omega)
  have hzz : z*z=conj z := by
    change phaseZ P (2*n)*phaseZ P (2*n)=conj (phaseZ P (2*n))
    rw [← phaseZ_add, phaseZ_conj,show 2*n+2*n= -(2*n)+6*n by omega,phaseZ_period]
  have hi := congrArg ComplexPair.im hzz
  simp only [im_mul,im_conj] at hi
  have hprod : z.im*(2*z.re+1)=0 := by grind
  have hlin : 2*z.re+1=0 := by grind
  have ht : (2:R)*(1/2)=1 := by grind [Field.div_eq_mul_inv, Field.mul_inv_cancel]
  have hr : z.re= -(1/2) := by grind
  have hnz := phaseZ_unit P (2*n)
  change norm z=1 at hnz
  rw [norm_components] at hnz
  have hh : (2*z.im)*(2*z.im)=3 := by grind
  refine ⟨z.im,hb,hh,ext hr rfl,?_⟩
  rw [show -2*n= -(2*n) by omega,← phaseZ_conj]
  exact ext hr rfl

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sqDist_rotate (z a c : ComplexPair R) (hz : norm z=1) :
    sqDist (z*a) (z*c)=sqDist a c := by
  have h : z*a-z*c=z*(a-c) := by grind
  rw [sqDist,h,norm_prod,hz]
  change 1*norm (a-c)=norm (a-c)
  grind

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem phaseZ_ne_zero (P : Phase R n) (i : Int) : phaseZ P i ≠ 0 := by
  have h := phaseZ_unit P i
  intro hz
  rw [hz,norm_components] at h
  change (0:R)*0+0*0=1 at h
  grind

theorem adjacent_det_ne (P : Phase R n) (hn : 0<n) (i : Int) :
    det (phaseZ P i) (phaseZ P (i+2*n)) ≠ 0 := by
  rw [phaseZ_add, det_next, phaseZ_unit]
  have hi : 0<(phaseZ P (2*n)).im := P.positive _ (by omega) (by omega)
  grind

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem segment_dot (P : Phase R n) (i r : Int) (x : ComplexPair R)
    (h : onSegment (phaseZ P (i-r)) (phaseZ P (i+r)) x) :
    dot x (phaseZ P i) = (phaseZ P r).re := by
  have ⟨ha,hb⟩ := chord_dot_values P.point P.zero P.add P.unit i r
  exact segment_preserves_line _ _ _ _ _ ha hb h

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
def onChord (P : Phase R n) (i r : Int) (x : ComplexPair R) : Prop :=
  onSegment (phaseZ P (i-r)) (phaseZ P (i+r)) x

theorem crossing_recovers_point (P : Phase R n) (hn : 0<n) (i r s : Int)
    (r0 : 0<r) (rB : r<3*n) (s0 : 0<s) (sB : s<3*n)
    (hs : A238822Even.OrderedChordPairs.meet P.point n r s)
    (x : ComplexPair R)
    (h1 : dot x (phaseZ P i) = (phaseZ P r).re)
    (h2 : dot x (phaseZ P (i+2*n)) = (phaseZ P s).re) :
    onChord P i r x ∧ onChord P (i+2*n) s x := by
  obtain ⟨y,hy,hz⟩ := (A238822Even.OrderedChordPairs.closed_segment_meet P.point n i r s hn
    P.zero P.antipode P.add P.unit P.positive r0 rB s0 sB).2 hs
  have hxy := intersect_unique _ _ x y (adjacent_det_ne P hn i)
    (h1.trans (segment_dot P i r y hy).symm)
    (h2.trans (segment_dot P (i+2*n) s y hz).symm)
  subst y
  exact ⟨hy,hz⟩

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem onChord_period (P : Phase R n) (i r : Int) (x : ComplexPair R) :
    onChord P (i+6*n) r x ↔ onChord P i r x := by
  unfold onChord
  rw [show i+6*n-r=(i-r)+6*n by omega,show i+6*n+r=(i+r)+6*n by omega,
    phaseZ_period,phaseZ_period]

theorem equilateral_rotate (z a c d : ComplexPair R) (hz : norm z=1) :
    Equilateral (z*a) (z*c) (z*d) ↔ Equilateral a c d := by
  unfold Equilateral
  rw [sqDist_rotate _ _ _ hz,sqDist_rotate _ _ _ hz,sqDist_rotate _ _ _ hz]
  have hzn : z≠0 := by
    intro he
    rw [he,norm_components] at hz
    change (0:R)*0+0*0=1 at hz
    grind
  have inj : z*a=z*c → a=c := by
    intro e
    have h : z*(a-c)=0 := by grind
    rcases no_zero_divisors _ _ h with h|h
    · exact False.elim (hzn h)
    · grind
  constructor
  · rintro ⟨hne,h1,h2⟩
    exact ⟨fun he => hne (congrArg (fun u => z*u) he),h1,h2⟩
  · rintro ⟨hne,h1,h2⟩
    exact ⟨fun he => hne (inj he),h1,h2⟩

theorem phase_frame (P : Phase R n) (hn : 0<n) (i r s t : Int) :
    ∃ a c d : ComplexPair R,
      (dot a (phaseZ P (i+2*n)) = (phaseZ P s).re ∧
       dot a (phaseZ P (i+4*n)) = (phaseZ P t).re ∧
       dot c (phaseZ P (i+4*n)) = (phaseZ P t).re ∧
       dot c (phaseZ P i) = (phaseZ P r).re ∧
       dot d (phaseZ P i) = (phaseZ P r).re ∧
       dot d (phaseZ P (i+2*n)) = (phaseZ P s).re) ∧
      (Equilateral a c d ↔ (phaseZ P r).re+(phaseZ P s).re+(phaseZ P t).re ≠ 0) := by
  obtain ⟨b,hb,hb2,hp,hm⟩ := thirds P hn
  let u := (phaseZ P r).re
  let v := (phaseZ P s).re
  let w := (phaseZ P t).re
  let z := phaseZ P i
  have hz : norm z=1 := phaseZ_unit P i
  have hz0 : phaseZ P i=z*unit₀ := by
    change z=z*(1:ComplexPair R)
    grind
  have hz1 : phaseZ P (i+2*n)=z*unit₁ b := by rw [phaseZ_add,hp]
  have hz2 : phaseZ P (i+4*n)=z*unit₂ b := by
    rw [show i+4*n=(i+(-2*n))+6*n by omega,phaseZ_period,phaseZ_add,hm]
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := incidences (show b ≠ 0 by grind) u v w
  refine ⟨z*point₀ b v w,z*point₁ b u w,z*point₂ b u v,?_,?_⟩
  · rw [hz0,hz1,hz2]
    simp only [dot_rotate _ _ _ hz]
    exact ⟨h1,h2,h4,h3,h5,h6⟩
  · exact (equilateral_rotate _ _ _ _ hz).trans (frame_equilateral_iff (by grind) hb2 u v w)

def ChordTriangle (P : Phase R n) (i r s t : Int) (a c d : ComplexPair R) : Prop :=
  Equilateral a c d ∧
    (onChord P (i+2*n) s a ∧ onChord P (i+4*n) t a) ∧
    (onChord P (i+4*n) t c ∧ onChord P i r c) ∧
    (onChord P i r d ∧ onChord P (i+2*n) s d)

theorem third_adjacent_det_ne (P : Phase R n) (hn : 0<n) (i : Int) :
    det (phaseZ P (i+4*n)) (phaseZ P i) ≠ 0 := by
  have h := adjacent_det_ne P hn (i+4*n)
  rw [show i+4*n+2*n=i+6*n by omega,phaseZ_period] at h
  exact h

theorem chordTriangle_unique (P : Phase R n) (hn : 0<n) (i r s t : Int)
    (a c d a' c' d' : ComplexPair R)
    (h : ChordTriangle P i r s t a c d) (h' : ChordTriangle P i r s t a' c' d') :
    a=a' ∧ c=c' ∧ d=d' := by
  obtain ⟨_,⟨as_,at_⟩,⟨ct,cr⟩,⟨dr,ds⟩⟩ := h
  obtain ⟨_,⟨as',at'⟩,⟨ct',cr'⟩,⟨dr',ds'⟩⟩ := h'
  have dot_eq {j k : Int} {x y : ComplexPair R} (hx : onChord P j k x)
      (hy : onChord P j k y) : dot x (phaseZ P j) = dot y (phaseZ P j) :=
    (segment_dot P j k x hx).trans (segment_dot P j k y hy).symm
  have hdet := adjacent_det_ne P hn (i+2*n)
  rw [show i+2*n+2*n=i+4*n by omega] at hdet
  exact ⟨intersect_unique _ _ _ _ hdet (dot_eq as_ as') (dot_eq at_ at'),
    intersect_unique _ _ _ _ (third_adjacent_det_ne P hn i) (dot_eq ct ct') (dot_eq cr cr'),
    intersect_unique _ _ _ _ (adjacent_det_ne P hn i) (dot_eq dr dr') (dot_eq ds ds')⟩

theorem chordTriangle_exists_iff (P : Phase R n) (hn : 0<n) (i r s t : Int)
    (r0 : 0<r) (rB : r<3*n) (s0 : 0<s) (sB : s<3*n) (t0 : 0<t) (tB : t<3*n) :
    (∃ a c d, ChordTriangle P i r s t a c d) ↔
      (2*n≤r+s ∧ r+s≤4*n ∧ 2*n≤s+t ∧ s+t≤4*n ∧ 2*n≤t+r ∧ t+r≤4*n) ∧
      (phaseZ P r).re+(phaseZ P s).re+(phaseZ P t).re ≠ 0 := by
  let meet := A238822Even.OrderedChordPairs.meet P.point n
  have criteria := A238822Even.OrderedChordPairs.all_three_meet_by_sums P.point n r s t hn
    P.zero P.antipode P.add P.unit P.positive r0 rB s0 sB t0 tB
  have he : i+4*n+2*n = i+6*n := by omega
  have hs : i+2*n+2*n = i+4*n := by omega
  have cm (j p q : Int) (p0 : 0<p) (pB : p<3*n) (q0 : 0<q) (qB : q<3*n)
      (x : ComplexPair R) (h1 : onChord P j p x) (h2 : onChord P (j+2*n) q x) :
      meet p q :=
    (A238822Even.OrderedChordPairs.closed_segment_meet P.point n j p q hn
      P.zero P.antipode P.add P.unit P.positive p0 pB q0 qB).1 ⟨x,h1,h2⟩
  obtain ⟨a,c,d,⟨aS,aT,cT,cR,dR,dS⟩,eq⟩ := phase_frame P hn i r s t
  constructor
  · rintro ⟨a',c',d',ee,⟨as',at'⟩,⟨ct',cr'⟩,⟨dr',ds'⟩⟩
    have ad : onChord P (i+2*n+2*n) t a' := by rwa [hs]
    have cd : onChord P (i+4*n+2*n) r c' := by rw [he,onChord_period]; exact cr'
    refine ⟨criteria.1 ⟨cm i r s r0 rB s0 sB d' dr' ds',
      cm (i+2*n) s t s0 sB t0 tB a' as' ad,
      cm (i+4*n) t r t0 tB r0 rB c' ct' cd⟩,?_⟩
    have hdet := adjacent_det_ne P hn (i+2*n)
    rw [hs] at hdet
    have ha := intersect_unique _ _ a' a hdet
      ((segment_dot P _ _ _ as').trans aS.symm) ((segment_dot P _ _ _ at').trans aT.symm)
    have hc := intersect_unique _ _ c' c (third_adjacent_det_ne P hn i)
      ((segment_dot P _ _ _ ct').trans cT.symm) ((segment_dot P _ _ _ cr').trans cR.symm)
    have hd := intersect_unique _ _ d' d (adjacent_det_ne P hn i)
      ((segment_dot P _ _ _ dr').trans dR.symm) ((segment_dot P _ _ _ ds').trans dS.symm)
    exact eq.1 (by rwa [ha,hc,hd] at ee)
  · intro ⟨h,hnz⟩
    obtain ⟨h1,h2,h3⟩ := criteria.2 h
    have yy : dot a (phaseZ P (i+2*n+2*n)) = (phaseZ P t).re := by rwa [hs]
    obtain ⟨as',at'⟩ := crossing_recovers_point P hn (i+2*n) s t s0 sB t0 tB h2 a aS yy
    have zz : dot c (phaseZ P (i+4*n+2*n)) = (phaseZ P r).re := by rwa [he,phaseZ_period]
    obtain ⟨ct',cr'⟩ := crossing_recovers_point P hn (i+4*n) t r t0 tB r0 rB h3 c cT zz
    obtain ⟨dr',ds'⟩ := crossing_recovers_point P hn i r s r0 rB s0 sB h1 d dR dS
    rw [hs] at at'
    rw [he,onChord_period] at cr'
    exact ⟨a,c,d,eq.2 hnz,⟨as',at'⟩,⟨ct',cr'⟩,⟨dr',ds'⟩⟩

end A238822.TriangleGeometry
