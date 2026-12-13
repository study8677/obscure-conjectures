import RadicalPower
import SharedAnchorSigns

namespace A359009.ChordSeparation

open Lean.Grind Std A401089 ComplexPair SupportFourier SupportGeometry UnlabelledChords
open A359009.RadicalPower A359009.OrderedGridSigns A359009.SharedAnchorSigns OrderedRing Field.IsOrdered
attribute [local instance] Ring.intCast Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
def side (a b x : ComplexPair R) : R := det (b-a) (x-a)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem side_affine (p q x y : ComplexPair R) (s : R) :
    side p q (affine s x y)=OrderedCircle.mix s (side p q x) (side p q y) := by
  simp only [side,det,affine,OrderedCircle.mix,re_sub,im_sub,re_add,im_add,real_mul]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem side_diff (p q x y : ComplexPair R) :
    side p q x-side p q y = -(side x y p-side x y q) := by
  simp only [side,det,re_sub,im_sub]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem affine_norm (c x y : ComplexPair R) (s : R) :
    norm (affine s x y-c) =
      (1-s)*norm (x-c)+s*norm (y-c)-s*(1-s)*norm (y-x) := by
  simp only [affine,norm,OrderedCircle.normSq,re_add,im_add,re_sub,im_sub,real_mul]
  grind

theorem collinear_affine (p q z : ComplexPair R) (hq : p≠q) (hs : side p q z=0) :
    ∃ t : R, z=affine t p q := by
  let d := q-p
  have hn : 0<norm d := norm_pos_of_ne_zero _ (by dsimp [d]; intro E; exact hq (by grind))
  let t := dot (z-p) d/norm d
  have hT : t*norm d=dot (z-p) d := by
    have hnz : norm d≠0 := by grind
    unfold t
    grind [Field.div_eq_mul_inv, Field.mul_inv_cancel]
  have F : z-p=real t*d := by
    apply intersect_unique d (quarter d) _ _ ?_ ?_ ?_
    · have E : det d (quarter d)=norm d := by unfold det quarter norm OrderedCircle.normSq; grind
      rw [E]
      grind
    · rw [dot_smul]
      have E : dot d d=norm d := by rw [dot_formula]; rfl
      rw [E]
      exact hT.symm
    · rw [dot_quarter_det,dot_smul,dot_quarter_det]
      have h0 : det d d=0 := by unfold det; grind
      change det d (z-p)=0 at hs
      rw [hs,h0]
      grind
  refine ⟨t,?_⟩
  have eq : affine t p q=p+real t*d := by
    unfold affine d
    apply ext <;> simp only [re_add,im_add,re_sub,im_sub,real_mul] <;> grind
  rw [eq,← F]; grind

theorem chords_separate (c p q x y : ComplexPair R) (r2 : R)
    (hp : norm (p-c)=r2) (hq : norm (q-c)=r2)
    (hx : norm (x-c)=r2) (hy : norm (y-c)=r2)
    (hpq : p≠q) (hxy : x≠y) (h : side p q x*side p q y<0) :
    side x y p*side x y q<0 := by
  let f := side p q x
  let g := side p q y
  have nzf : f≠0 := by intro e; change f*g<0 at h; rw [e] at h; grind
  have nzg : g≠0 := by intro e; change f*g<0 at h; rw [e] at h; grind
  have hpos : (f≤0 ∧ 0≤g) ∨ (g≤0 ∧ 0≤f) := by
    by_cases F : 0≤f <;> by_cases G : 0≤g
    · have hh := mul_nonneg F G
      change f*g<0 at h
      grind
    · exact Or.inr ⟨by grind,F⟩
    · exact Or.inl ⟨by grind,G⟩
    · have hh := mul_nonneg (show 0≤ -f by grind) (show 0≤ -g by grind)
      change f*g<0 at h
      grind
  obtain ⟨s,hs,hs1,hm⟩ := (OrderedCircle.mix_between f g 0).2 hpos
  have s0 : 0<s := by
    by_cases hS : 0<s
    · exact hS
    · have ee : s=0 := by grind
      rw [ee] at hm
      unfold OrderedCircle.mix at hm
      exact False.elim (nzf (by grind))
  have sb : s<1 := by
    by_cases hS : s<1
    · exact hS
    · have ee : s=1 := by grind
      rw [ee] at hm
      unfold OrderedCircle.mix at hm
      exact False.elim (nzg (by grind))
  let z := affine s x y
  have zline : side p q z=0 := (side_affine p q x y s).trans hm
  have zdisk : norm (z-c)<r2 := by
    change norm (affine s x y-c)<r2
    rw [affine_norm,hx,hy]
    have P := mul_pos (mul_pos s0 (show 0<1-s by grind))
        (norm_pos_of_ne_zero (y-x) (by intro E; exact hxy (by grind)))
    grind
  obtain ⟨t,ht⟩ := collinear_affine p q z hpq zline
  rw [ht,affine_norm,hp,hq] at zdisk
  have pp : 0<norm (q-p) :=
    norm_pos_of_ne_zero _ (by intro E; exact hpq (by grind))
  have tb : 0<t ∧ t<1 := by
    by_cases t0 : 0<t <;> by_cases t1 : t<1
    · exact ⟨t0,t1⟩
    · have E := mul_nonneg (mul_nonneg (show 0≤t by grind) (show 0≤t-1 by grind)) (show 0≤norm (q-p) by grind)
      grind
    · have E := mul_nonneg (mul_nonneg (show 0≤ -t by grind) (show 0≤1-t by grind)) (show 0≤norm (q-p) by grind)
      grind
    · grind
  have hZ : side x y z=0 := by
    change side x y (affine s x y)=0
    rw [side_affine]
    have one : side x y x=0 := by simp only [side,det,re_sub,im_sub]; grind
    have two : side x y y=0 := by simp only [side,det,re_sub,im_sub]; grind
    rw [one,two]
    unfold OrderedCircle.mix
    grind
  rw [ht,side_affine] at hZ
  unfold OrderedCircle.mix at hZ
  let A := side x y p
  let B := side x y q
  change (1-t)*A+t*B=0 at hZ
  have A0 : A≠0 := by
    intro ee
    have B0 : B=0 := by grind
    have E := side_diff p q x y
    change side p q x-side p q y= -(A-B) at E
    have EQ : side p q x=side p q y := by grind
    rw [EQ] at h
    have sqn := sq_nonneg (a:=side p q y)
    rw [Semiring.pow_two] at sqn
    grind
  by_cases hA : 0<A
  · have hP : 0<(1-t)*A := mul_pos (by grind) hA
    have hB : B<0 := by
      by_cases hN : 0≤B
      · have h2 := mul_nonneg (show 0≤t by grind) hN
        grind
      · grind
    exact mul_neg_of_pos_of_neg hA hB
  · have hn : A<0 := by grind
    have hP : (1-t)*A<0 := mul_neg_of_pos_of_neg (by grind) hn
    have hB : 0<B := by
      by_cases hN : B≤0
      · have h2 := mul_nonneg (show 0≤t by grind) (show 0≤ -B by grind)
        grind
      · grind
    exact mul_neg_of_neg_of_pos hn hB

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem radial_eq (a b z : ComplexPair R) (h : residual a b z=0) :
    norm (z-(a+b))=norm (b-a) := by
  rw [residual,A359009.AnchorIntersections.circle_residual] at h
  grind

theorem separating_power_intersections (a b e f p q x y : ComplexPair R)
    (px : residual a b p=0) (qx : residual a b q=0)
    (xx : residual a b x=0) (yx : residual a b y=0)
    (py : residual e f p=0) (qy : residual e f q=0)
    (hpq : p≠q) (hxy : x≠y) (h : residual e f x*residual e f y<0) :
    side x y p*side x y q<0 := by
  let L := a+b-e-f
  let d := q-p
  have Q (z : ComplexPair R) (hz : residual a b z=0) :
      residual e f z=2*dot (z-p) L := by
    have A := radical_residual a b e f z
    have B := radical_residual a b e f p
    rw [hz] at A
    rw [px,py] at B
    rw [dot_sub]
    change residual e f z-0=2*(dot z L-2*(dot a b-dot e f)) at A
    change 0-0=2*(dot p L-2*(dot a b-dot e f)) at B
    grind
  have xE := Q x xx
  have yE := Q y yx
  have qE := Q q qx
  rw [qy] at qE
  have orth : dot d L=0 := by
    change 0=2*dot d L at qE
    grind
  have ln : L≠0 := by
    intro e
    rw [e,dot_zero_right] at xE
    grind
  have dn : d≠0 := by
    intro e
    exact hpq (by dsimp [d] at e; grind)
  have lp := norm_pos_of_ne_zero L ln
  have dp := norm_pos_of_ne_zero d dn
  have linP : dot (x-p) L*dot (y-p) L<0 := by
    rw [xE,yE] at h
    by_cases g : 0≤dot (x-p) L*dot (y-p) L
    · have E := mul_nonneg (show (0:R)≤4 by grind) g
      grind
    · grind
  have K := dot_by_normal d L (x-p) (y-p) orth
  have g : side p q x*side p q y<0 := by
    change det d (x-p)*det d (y-p)<0
    have K1 : (norm d*norm d)*(dot (x-p) L*dot (y-p) L)<0 :=
      mul_neg_of_pos_of_neg (mul_pos dp dp) linP
    rw [K] at K1
    by_cases hn : 0≤det d (x-p)*det d (y-p)
    · have K2 := mul_nonneg (show 0≤norm d*norm L from Std.le_of_lt (mul_pos dp lp)) hn
      grind
    · grind
  exact chords_separate (a+b) p q x y (norm (b-a))
    (radial_eq _ _ _ px) (radial_eq _ _ _ qx) (radial_eq _ _ _ xx) (radial_eq _ _ _ yx)
    hpq hxy g

theorem secant_at_most_two (c p q z : ComplexPair R) (r2 : R)
    (hp : norm (p-c)=r2) (hq : norm (q-c)=r2) (hz : norm (z-c)=r2)
    (hpq : p≠q) (hl : side p q z=0) : z=p ∨ z=q := by
  obtain ⟨t,e⟩ := collinear_affine p q z hpq hl
  rw [e,affine_norm,hp,hq] at hz
  have hD := norm_pos_of_ne_zero (q-p) (by intro E; exact hpq (by grind))
  have h : t*(1-t)=0 := by
    have H : t*(1-t)*norm (q-p)=0 := by grind
    grind
  have A : t=0 ∨ t=1 := by grind
  rcases A with E|E
  · left
    rw [e,E]
    unfold affine
    apply ext <;> simp only [re_add,im_add,real_mul] <;> grind
  · right
    rw [e,E]
    unfold affine
    apply ext <;> simp only [re_add,im_add,real_mul] <;> grind

end A359009.ChordSeparation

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
