import SupportFourier

namespace A401089.SupportGeometry

open Lean.Grind Std ComplexPair SupportFourier OrderedRing Field.IsOrdered

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def unitPhase5 (P : Int → R × R) (n : Int) (hn : 0<n)
    (h0 : P 0=(1,0)) (hN : P (10*n)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j : Int, 0<j → j<10*n → 0<(P j).2) : Phase5 R where
  atIndex j := ofPair (P (4*n*j))
  zero := by
    simp only [Int.mul_zero,h0]
    rfl
  add i j := by rw [show 4*n*(i+j)=4*n*i+4*n*j by grind,ha,ofPair_mul]
  period := by
    rw [show 4*n*5=10*n+10*n by omega,ha,hN,ofPair_mul]
    rw [show (1:ComplexPair R)=real (1:R) by rfl]
    apply ComplexPair.ext <;> simp only [ofPair,re_mul,im_mul,re_real,im_real] <;> grind
  nontrivial := by
    intro h
    have hi := congrArg ComplexPair.im h
    have hh := hs (4*n) (by omega) (by omega)
    change (P (4*n*1)).2 = (0:R) at hi
    rw [Int.mul_one] at hi
    grind
  conjugate j := by
    rw [show 4*n*(-j) = -(4*n*j) by grind,OrderedCircle.unit_phase_conj P h0 ha hu]
    rfl

theorem unitPhase5_props (P : Int → R × R) (n : Int) (hn : 0<n)
    (h0 : P 0=(1,0)) (hN : P (10*n)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j : Int, 0<j → j<10*n → 0<(P j).2) :
    let w := unitPhase5 P n hn h0 hN ha hu hs
    (∀ j, norm (w.atIndex j)=1) ∧
    0<(w.atIndex 1).im ∧ (-1:R)<(w.atIndex 1).re ∧
      (w.atIndex 1).re<1 ∧ (w.atIndex 2).re<(w.atIndex 1).re := by
  dsimp only
  let w := unitPhase5 P n hn h0 hN ha hu hs
  have hU (j : Int) : norm (w.atIndex j)=1 := hu (4*n*j)
  have hI : 0<(w.atIndex 1).im := by
    change 0<(P (4*n*1)).2
    rw [Int.mul_one]
    exact hs (4*n) (by omega) (by omega)
  have hsq := hU 1
  unfold norm OrderedCircle.normSq at hsq
  have hi2 := mul_pos hI hI
  have hR : (-1:R)<(w.atIndex 1).re ∧ (w.atIndex 1).re<1 := by
    let a := (w.atIndex 1).re
    have hh : a*a<1 := by grind
    constructor
    · by_cases h : (-1:R)<a
      · exact h
      · have hp := mul_nonneg (show 0 ≤ -1-a by grind) (show 0 ≤ 1-a by grind)
        grind
    · by_cases h : a<1
      · exact h
      · have hp := mul_nonneg (show 0 ≤ a-1 by grind) (show 0 ≤ a+1 by grind)
        grind
  have hlt := OrderedCircle.ordered_unit_phase P (10*n) (2*n) (4*n)
    h0 hN ha hu hs (by omega) (by omega) (by omega) (by omega)
  have hLt' := hlt.2.2.mpr ⟨by omega,by omega⟩
  change (P (4*n+4*n)).1 < (P (2*n+2*n)).1 at hLt'
  refine ⟨hU,hI,hR.1,hR.2,?_⟩
  change (P (4*n*2)).1 < (P (4*n*1)).1
  have he1 : 4*n*2=4*n+4*n := by omega
  have he2 : 4*n*1=2*n+2*n := by omega
  rw [he1,he2]
  exact hLt'

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_add (a b c : ComplexPair R) : dot (a+b) c = dot a c+dot b c := by
  unfold dot
  rw [Semiring.right_distrib,re_add]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_smul (r : R) (a b : ComplexPair R) : dot (real r*a) b = r*dot a b := by
  unfold dot
  rw [Semiring.mul_assoc,real_mul]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_phase (w : Phase5 R) (j k : Int) :
    dot (w.atIndex j) (w.atIndex k) = (w.atIndex (j-k)).re := by
  unfold dot
  rw [w.conjugate,show j-k=j+ -k by omega,w.add]

def vertex (w : Phase5 R) (ρ : R) (c : ComplexPair R) (j : Int) : ComplexPair R :=
  c+real (ρ/(1+(w.atIndex 1).re))*(w.atIndex j+w.atIndex (j+1))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem vertex_projects (w : Phase5 R) (ρ : R) (c : ComplexPair R) (j k : Int) :
    dot (vertex w ρ c j) (w.atIndex k) =
      dot c (w.atIndex k) + ρ/(1+(w.atIndex 1).re) *
        ((w.atIndex (j-k)).re+(w.atIndex (j-k+1)).re) := by
  unfold vertex
  rw [dot_add,dot_smul,dot_add,dot_phase,dot_phase,show j+1-k=j-k+1 by omega]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem phase_re_neg (w : Phase5 R) (j : Int) : (w.atIndex (-j)).re=(w.atIndex j).re := by
  rw [← w.conjugate,re_conj]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem projection_table (w : Phase5 R) (m : Int) :
    (w.atIndex m).re+(w.atIndex (m+1)).re =
      if m%5=0 ∨ m%5=4 then 1+(w.atIndex 1).re
      else if m%5=2 then 2*(w.atIndex 2).re
      else (w.atIndex 1).re+(w.atIndex 2).re := by
  let r := m%5
  have e0 : w.atIndex m=w.atIndex r := phase5_reduce w m
  have e1 : w.atIndex (m+1)=w.atIndex (r+1) := by
    have h := w.add m 1
    rw [e0,← w.add] at h
    exact h
  have e3 : (w.atIndex 3).re=(w.atIndex 2).re := by
    rw [show (3:Int)= -2+5 by decide,phase5_add_period,phase_re_neg]
  have e4 : (w.atIndex 4).re=(w.atIndex 1).re := by
    rw [show (4:Int)= -1+5 by decide,phase5_add_period,phase_re_neg]
  rw [e0,e1]
  change _ = if r=0 ∨ r=4 then _ else if r=2 then _ else _
  have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by dsimp [r]; omega
  rcases hr with h0|h1|h2|h3|h4
  · rw [h0,ite_eq_left (Or.inl rfl)]
    change (w.atIndex 0).re+(w.atIndex 1).re=_
    rw [w.zero]
    rfl
  · rw [h1,ite_eq_right (by decide),ite_eq_right (by decide)]
    rfl
  · rw [h2,ite_eq_right (by decide),ite_eq_left rfl]
    change (w.atIndex 2).re+(w.atIndex 3).re=_
    rw [e3]
    grind
  · rw [h3,ite_eq_right (by decide),ite_eq_right (by decide)]
    change (w.atIndex 3).re+(w.atIndex 4).re=_
    rw [e3,e4]
    grind
  · rw [h4,ite_eq_left (Or.inr rfl)]
    change (w.atIndex 4).re+(w.atIndex 5).re=_
    rw [e4,w.period]
    change (w.atIndex 1).re+1=_
    grind

theorem convex_support (w : Phase5 R) (ρ : R) (c : ComplexPair R)
    (hρ : 0<ρ) (hglo : (-1:R)<(w.atIndex 1).re)
    (hghi : (w.atIndex 1).re<1) (hg2 : (w.atIndex 2).re<(w.atIndex 1).re)
    (j k : Int) :
    let U := (j-k)%5=0 ∨ (j-k)%5=4
    let s := dot c (w.atIndex k)+ρ
    let d := dot (vertex w ρ c j) (w.atIndex k)
    (U → d=s) ∧ (¬U → d<s) := by
  dsimp only
  rw [vertex_projects,projection_table]
  let a := (w.atIndex 1).re
  let b := (w.atIndex 2).re
  have hd : 0<1+a := by grind
  have hscale : 0<ρ/(1+a) := by
    rw [Field.div_eq_mul_inv]
    exact mul_pos hρ (inv_pos_iff.mpr hd)
  have hcancel : (ρ/(1+a))*(1+a)=ρ := by
    rw [Field.div_eq_mul_inv]
    have hc : (1+a)⁻¹*(1+a)=1 := Field.inv_mul_cancel (by grind)
    grind
  constructor
  · intro h
    rw [ite_eq_left h,hcancel]
  · intro h
    rw [ite_eq_right h]
    let t := if (j-k)%5=2 then 2*b else a+b
    have ht : t<1+a := by
      unfold t
      split <;> grind
    have hh := mul_lt_mul_of_pos_left ht hscale
    rw [hcancel] at hh
    grind


def det (a b : ComplexPair R) : R := a.re*b.im-a.im*b.re

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem det_next (u w : ComplexPair R) : det u (u*w) = norm u*w.im := by
  simp only [det,re_mul,im_mul,norm,OrderedCircle.normSq]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem intersect_unique (a b x y : ComplexPair R)
    (hn : det a b ≠ 0) (hx : dot x a=dot y a) (hy : dot x b=dot y b) : x=y := by
  have dot_formula (x y : ComplexPair R) : dot x y=x.re*y.re+x.im*y.im := by
    simp only [dot,re_mul,re_conj,im_conj]
    grind
  rw [dot_formula,dot_formula] at hx hy
  have hr : det a b*(x.re-y.re)=0 := by
    calc
      det a b*(x.re-y.re) =
          b.im*(x.re*a.re+x.im*a.im-(y.re*a.re+y.im*a.im)) -
          a.im*(x.re*b.re+x.im*b.im-(y.re*b.re+y.im*b.im)) := by unfold det; grind
      _ = 0 := by rw [hx,hy]; grind
  have hi : det a b*(x.im-y.im)=0 := by
    calc
      det a b*(x.im-y.im) =
          a.re*(x.re*b.re+x.im*b.im-(y.re*b.re+y.im*b.im)) -
          b.re*(x.re*a.re+x.im*a.im-(y.re*a.re+y.im*a.im)) := by unfold det; grind
      _ = 0 := by rw [hx,hy]; grind
  apply ComplexPair.ext <;> grind

theorem adjacent_support_intersect_unique
    (w : Phase5 R) (hu : ∀ j, norm (w.atIndex j)=1)
    (hi : 0<(w.atIndex 1).im) (j : Int) (x y : ComplexPair R)
    (hx : dot x (w.atIndex j)=dot y (w.atIndex j))
    (hy : dot x (w.atIndex (j+1))=dot y (w.atIndex (j+1))) : x=y := by
  apply intersect_unique _ _ _ _ ?_ hx hy
  rw [w.add,det_next,hu]
  grind

theorem rebuilt_vertex_unique (w : Phase5 R) (hu : ∀ j, norm (w.atIndex j)=1)
    (hi : 0<(w.atIndex 1).im) (ρ : R) (c : ComplexPair R) (hρ : 0<ρ)
    (hgl : (-1:R)<(w.atIndex 1).re) (hgu : (w.atIndex 1).re<1)
    (hg2 : (w.atIndex 2).re<(w.atIndex 1).re) (j : Int) :
    ∃ v : ComplexPair R,
      dot v (w.atIndex j)=dot c (w.atIndex j)+ρ ∧
      dot v (w.atIndex (j+1))=dot c (w.atIndex (j+1))+ρ ∧
      ∀ x : ComplexPair R,
        dot x (w.atIndex j)=dot c (w.atIndex j)+ρ →
        dot x (w.atIndex (j+1))=dot c (w.atIndex (j+1))+ρ → x=v := by
  let v := vertex w ρ c j
  have h1 := (convex_support w ρ c hρ hgl hgu hg2 j j).1 (Or.inl (by omega))
  have h2 := (convex_support w ρ c hρ hgl hgu hg2 j (j+1)).1 (Or.inr (by omega))
  refine ⟨v,h1,h2,fun x hx hy =>?_⟩
  exact adjacent_support_intersect_unique w hu hi j x v (hx.trans h1.symm) (hy.trans h2.symm)

theorem positive_support_reconstruction (w : Phase5 R) (h : Int → R)
    (hz : mode w h 2=0) (hmean : 0<sum5 h)
    (hu : ∀ j, norm (w.atIndex j)=1) (hi : 0<(w.atIndex 1).im)
    (hgl : (-1:R)<(w.atIndex 1).re) (hgu : (w.atIndex 1).re<1)
    (hg2 : (w.atIndex 2).re<(w.atIndex 1).re) :
    let ρ := sum5 h / 5
    let c := real ((2:R)/5)*mode w h 1
    let v := vertex w ρ c
    (∀ j : Int, 0≤j → j<5 → h j=dot c (w.atIndex j)+ρ) ∧
    (∀ j k : Int, 0≤k → k<5 → ((j-k)%5=0 ∨ (j-k)%5=4 →
      dot (v j) (w.atIndex k)=h k) ∧
      (¬((j-k)%5=0 ∨ (j-k)%5=4) → dot (v j) (w.atIndex k)<h k)) ∧
    (∀ j : Int, ∀ x : ComplexPair R,
      dot x (w.atIndex j)=dot c (w.atIndex j)+ρ →
      dot x (w.atIndex (j+1))=dot c (w.atIndex (j+1))+ρ → x=v j) := by
  dsimp only
  let ρ := sum5 h / 5
  let c := real ((2:R)/5)*mode w h 1
  have hp : 0<ρ := by
    unfold ρ
    rw [Field.div_eq_mul_inv]
    exact mul_pos hmean (inv_pos_iff.mpr (by grind))
  have hs (j : Int) (hj0 : 0≤j) (hj5 : j<5) : h j=dot c (w.atIndex j)+ρ := by
    have h' : h j=ρ+dot c (w.atIndex j) := recovered_support w h hz j hj0 hj5
    grind
  refine ⟨hs,?_,?_⟩
  · intro j k hk0 hk5
    rw [hs k hk0 hk5]
    exact convex_support w ρ c hp hgl hgu hg2 j k
  · intro j x hx hy
    have h1 := (convex_support w ρ c hp hgl hgu hg2 j j).1 (Or.inl (by omega))
    have h2 := (convex_support w ρ c hp hgl hgu hg2 j (j+1)).1 (Or.inr (by omega))
    exact adjacent_support_intersect_unique w hu hi j x _ (hx.trans h1.symm) (hy.trans h2.symm)


omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem vertex_rotate (w : Phase5 R) (ρ : R) (c : ComplexPair R) (j : Int) :
    vertex w ρ c (j+1)-c=(vertex w ρ c j-c)*w.atIndex 1 := by
  unfold vertex
  let A := real (ρ/(1+(w.atIndex 1).re))
  let Q := w.atIndex 1
  have h1 : w.atIndex (j+1)=w.atIndex j*Q := w.add j 1
  have h2 : w.atIndex (j+1+1)=w.atIndex (j+1)*Q := w.add (j+1) 1
  change c+A*(w.atIndex (j+1)+w.atIndex (j+1+1))-c =
    (c+A*(w.atIndex j+w.atIndex (j+1))-c)*Q
  calc
    _ = A*(w.atIndex (j+1)+w.atIndex (j+1+1)) := by grind
    _ = A*(w.atIndex j*Q+w.atIndex (j+1)*Q) :=
      congrArg (fun q => A*q) ((congrArg (fun q => q+w.atIndex (j+1+1)) h1).trans
        (congrArg (fun q => w.atIndex j*Q+q) h2))
    _ = _ := by grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem vertex_period (w : Phase5 R) (ρ : R) (c : ComplexPair R) (j : Int) :
    vertex w ρ c (j+5)=vertex w ρ c j := by
  unfold vertex
  rw [show j+5+1=j+1+5 by omega,phase5_add_period,phase5_add_period]

theorem vertex_distinct (w : Phase5 R) (ρ : R) (c : ComplexPair R)
    (hρ : 0<ρ) (hgl : (-1:R)<(w.atIndex 1).re) (hgu : (w.atIndex 1).re<1)
    (hg2 : (w.atIndex 2).re<(w.atIndex 1).re)
    {j k : Int} (hne : j%5≠k%5) : vertex w ρ c j≠vertex w ρ c k := by
  intro he
  have support_origin (l : Int) (hl : l=k ∨ l=k+1) :
      dot (vertex w ρ c k) (w.atIndex l)=dot c (w.atIndex l)+ρ := by
    apply (convex_support w ρ c hρ hgl hgu hg2 k l).1
    omega
  have shared (l : Int) (hl : l=k ∨ l=k+1) : (j-l)%5=0 ∨ (j-l)%5=4 := by
    by_cases h : (j-l)%5=0 ∨ (j-l)%5=4
    · exact h
    · have hp := (convex_support w ρ c hρ hgl hgu hg2 j l).2 h
      rw [he,support_origin l hl] at hp
      grind
  have h1 := shared k (Or.inl rfl)
  have h2 := shared (k+1) (Or.inr rfl)
  omega

def affine (t : R) (a b : ComplexPair R) : ComplexPair R :=
  real (1-t)*a+real t*b

def onSegment (a b x : ComplexPair R) : Prop :=
  ∃ t : R, 0≤t ∧ t≤1 ∧ x=affine t a b

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem affine_support_value (a b u : ComplexPair R) (t s : R)
    (ha : dot a u=s) (hb : dot b u=s) : dot (affine t a b) u=s := by
  rw [affine,dot_add,dot_smul,dot_smul,ha,hb]
  grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem segment_preserves_line (a b x u : ComplexPair R) (s : R)
    (ha : dot a u=s) (hb : dot b u=s) (h : onSegment a b x) : dot x u=s := by
  obtain ⟨t,_,_,rfl⟩ := h
  exact affine_support_value _ _ _ _ _ ha hb

theorem segment_convex (a b x y : ComplexPair R) (t : R)
    (h0 : 0≤t) (h1 : t≤1) (hx : onSegment a b x) (hy : onSegment a b y) :
    onSegment a b (affine t x y) := by
  obtain ⟨r,hr0,hr1,rfl⟩ := hx
  obtain ⟨s,hs0,hs1,rfl⟩ := hy
  let k := (1-t)*r+t*s
  have htp : 0≤1-t := by grind
  have ha := mul_nonneg htp hr0
  have hb := mul_nonneg h0 hs0
  have hc := mul_nonneg htp (show 0≤1-r by grind)
  have hd := mul_nonneg h0 (show 0≤1-s by grind)
  refine ⟨k,by dsimp [k]; grind,by dsimp [k]; grind,?_⟩
  apply ComplexPair.ext <;> simp only [affine,re_add,im_add,real_mul,k] <;> grind

/-- If each consecutive pair of specified chords meets, their intersection
points are the rebuilt polygon vertices; their edges lie on the chords. -/
theorem rebuilt_edges_on_chords (w : Phase5 R) (ρ : R) (c : ComplexPair R)
    (hρ : 0<ρ) (hgl : (-1:R)<(w.atIndex 1).re) (hgu : (w.atIndex 1).re<1)
    (hg2 : (w.atIndex 2).re<(w.atIndex 1).re)
    (hu : ∀ j, norm (w.atIndex j)=1) (hi : 0<(w.atIndex 1).im)
    (a b : Int → ComplexPair R)
    (ha : ∀ j, dot (a j) (w.atIndex j)=dot c (w.atIndex j)+ρ)
    (hb : ∀ j, dot (b j) (w.atIndex j)=dot c (w.atIndex j)+ρ)
    (hx : ∀ j, ∃ x, onSegment (a j) (b j) x ∧ onSegment (a (j+1)) (b (j+1)) x) :
    ∀ j : Int, ∀ t : R, 0≤t → t≤1 →
      onSegment (a j) (b j) (affine t (vertex w ρ c (j-1)) (vertex w ρ c j)) := by
  have membership (j : Int) :
      onSegment (a j) (b j) (vertex w ρ c j) ∧
      onSegment (a (j+1)) (b (j+1)) (vertex w ρ c j) := by
    obtain ⟨v,hv,hw⟩ := hx j
    have h1 := segment_preserves_line _ _ _ _ _ (ha j) (hb j) hv
    have h2 := segment_preserves_line _ _ _ _ _ (ha (j+1)) (hb (j+1)) hw
    have hs1 := (convex_support w ρ c hρ hgl hgu hg2 j j).1 (Or.inl (by omega))
    have hs2 := (convex_support w ρ c hρ hgl hgu hg2 j (j+1)).1 (Or.inr (by omega))
    have eq := adjacent_support_intersect_unique w hu hi j v _
      (h1.trans hs1.symm) (h2.trans hs2.symm)
    exact ⟨eq ▸ hv,eq ▸ hw⟩
  intro j t ht0 ht1
  have hs := (membership (j-1)).2
  rw [show j-1+1=j by omega] at hs
  exact segment_convex _ _ _ _ _ ht0 ht1 hs (membership j).1


def meets (a b c d : ComplexPair R) : Prop :=
  ∃ x, onSegment a b x ∧ onSegment c d x

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem meets_affine (a b c d : ComplexPair R) :
    meets a b c d ↔ ∃ s t : R, 0≤s ∧ s≤1 ∧ 0≤t ∧ t≤1 ∧
      affine s a b=affine t c d := by
  constructor
  · rintro ⟨x,⟨s,hs,hs',hx⟩,⟨t,ht,ht',hy⟩⟩
    exact ⟨s,t,hs,hs',ht,ht',hx.symm.trans hy⟩
  · rintro ⟨s,t,hs,hs',ht,ht',h⟩
    exact ⟨affine s a b,⟨s,hs,hs',rfl⟩,⟨t,ht,ht',h⟩⟩

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem affine_rotate (u a b : ComplexPair R) (t : R) :
    affine t (u*a) (u*b)=u*affine t a b := by unfold affine; grind

theorem meets_rotate (u a b c d : ComplexPair R) (hu : u≠0) :
    meets (u*a) (u*b) (u*c) (u*d) ↔ meets a b c d := by
  rw [meets_affine,meets_affine]
  constructor
  · rintro ⟨s,t,hs,hs',ht,ht',h⟩
    rw [affine_rotate,affine_rotate] at h
    have h' : u*(affine s a b-affine t c d)=0 := by grind
    have he := (no_zero_divisors _ _ h').resolve_left hu
    exact ⟨s,t,hs,hs',ht,ht',by grind⟩
  · rintro ⟨s,t,hs,hs',ht,ht',h⟩
    exact ⟨s,t,hs,hs',ht,ht',by rw [affine_rotate,affine_rotate,h]⟩

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem affine_components (t : R) (a b : ComplexPair R) :
    affine t a b = ⟨OrderedCircle.mix t a.re b.re, OrderedCircle.mix t a.im b.im⟩ := by
  apply ComplexPair.ext <;> simp only [affine,real_mul,re_add,im_add,OrderedCircle.mix]

theorem cyclic_chords_meet (P : Int → R × R) (N s t e f : Int)
    (h0 : P 0=(1,0)) (hN : P N=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<N → 0<(P j).2)
    (ht : 0<t) (he : 0<e) (hf : 0<f)
    (htN : t+t<N) (heN : e+e<N) (hfN : f+f<N) :
    let z (j : Int) := ofPair (P (j+j))
    meets (z (s-e)) (z (s+e)) (z (s+t-f)) (z (s+t+f)) ↔
      e-f≤t ∧ f-e≤t ∧ t≤e+f ∧ e+f≤N-t := by
  dsimp only
  let z (j : Int) := ofPair (P (j+j))
  change meets (z (s-e)) (z (s+e)) (z (s+t-f)) (z (s+t+f)) ↔ _
  have addz (i j : Int) : z (i+j)=z i*z j := by
    change ofPair (P (i+j+(i+j)))=_
    rw [show i+j+(i+j)=(i+i)+(j+j) by omega,ha,ofPair_mul]
  have zunit : norm (z s)=1 := hu (s+s)
  have nz : z s≠0 := by
    intro h
    rw [h] at zunit
    change (0:R)*0+0*0=1 at zunit
    grind
  rw [show s-e=s+ -e by omega,show s+t-f=s+(t-f) by omega,
    show s+t+f=s+(t+f) by omega, addz s (-e), addz s e, addz s (t-f), addz s (t+f),
    meets_rotate _ _ _ _ _ nz]
  have qneg : z (-e)=conj (z e) := by
    change ofPair (P (-e+ -e))=_
    rw [show -e+ -e= -(e+e) by omega,OrderedCircle.unit_phase_conj P h0 ha hu]
    rfl
  rw [qneg,meets_affine]
  have hgeom := OrderedCircle.adjacent_chords P N t e f h0 hN ha hu hs ht he hf htN heN hfN
  apply Iff.trans _ hgeom
  constructor
  · rintro ⟨s,u,hs,hs',hu,hu',h⟩
    rw [affine_components,affine_components] at h
    exact ⟨u,s,hu,hu',hs,hs',(congrArg ComplexPair.re h).symm,
      (congrArg ComplexPair.im h).symm⟩
  · rintro ⟨s,u,hs,hs',hu,hu',hRe,hIm⟩
    refine ⟨u,s,hu,hu',hs,hs',?_⟩
    rw [affine_components,affine_components]
    exact ComplexPair.ext hRe.symm hIm.symm


def circleZ (P : Int → R × R) (a : Int) : ComplexPair R := ofPair (P (a+a))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem circleZ_add (P : Int → R × R)
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b)) (a b : Int) :
    circleZ P (a+b)=circleZ P a*circleZ P b := by
  unfold circleZ
  rw [show a+b+(a+b)=(a+a)+(b+b) by omega,ha,ofPair_mul]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem circleZ_conj (P : Int → R × R) (h0 : P 0=(1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1) (a : Int) :
    conj (circleZ P a)=circleZ P (-a) := by
  unfold circleZ
  rw [show -a+ -a= -(a+a) by omega,OrderedCircle.unit_phase_conj P h0 ha hu]
  rfl

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem chord_dot_values (P : Int → R × R) (h0 : P 0=(1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1) (a e : Int) :
    dot (circleZ P (a-e)) (circleZ P a)=(circleZ P e).re ∧
    dot (circleZ P (a+e)) (circleZ P a)=(circleZ P e).re := by
  have hh (j : Int) : dot (circleZ P (a+j)) (circleZ P a)=(circleZ P j).re := by
    unfold dot
    rw [circleZ_conj P h0 ha hu,← circleZ_add P ha,show a+j+ -a=j by omega]
  rw [show a-e=a+ -e by omega,hh,hh,← circleZ_conj P h0 ha hu]
  exact ⟨rfl,rfl⟩

/-- Construct the five nondegenerate regular sides, with exact incidences
on the selected chord segments, from Fourier and integer chord data. -/
theorem offsets_rebuild_geometry (P : Int → R × R) (n : Int) (hn : 0<n)
    (h0 : P 0=(1,0)) (hN : P (10*n)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<10*n → 0<(P j).2)
    (e : Int → Int) (he : ∀ j, 0<e j ∧ e j<5*n) (he5 : ∀ j, e (j+5)=e j)
    (hf : ∀ j, e j-e (j+1)≤2*n ∧ e (j+1)-e j≤2*n ∧
      2*n≤e j+e (j+1) ∧ e j+e (j+1)≤8*n)
    (hmean : 0<sum5 (fun j => (circleZ P (e j)).re))
    (hmode : mode (unitPhase5 P n hn h0 hN ha hu hs)
      (fun j => (circleZ P (e j)).re) 2=0) :
    let w := unitPhase5 P n hn h0 hN ha hu hs
    let a (j : Int) := circleZ P (2*n*j-e j)
    let b (j : Int) := circleZ P (2*n*j+e j)
    ∃ c : ComplexPair R, ∃ v : Int → ComplexPair R,
      0<(v 0-c).re ∧ (∀ j, v (j+1)-c=(v j-c)*w.atIndex 1) ∧
      (∀ j, v (j+5)=v j) ∧
      (∀ j k, j%5≠k%5 → v j≠v k) ∧
      ∀ j t, 0≤t → t≤1 → onSegment (a j) (b j) (affine t (v (j-1)) (v j)) := by
  dsimp only
  let w := unitPhase5 P n hn h0 hN ha hu hs
  let z := circleZ P
  let h (j : Int) := (z (e j)).re
  let ρ := sum5 h / 5
  let c := real ((2:R)/5)*mode w h 1
  let a (j : Int) := z (2*n*j-e j)
  let b (j : Int) := z (2*n*j+e j)
  obtain ⟨nw,hi,hgl,hgu,hg2⟩ := unitPhase5_props P n hn h0 hN ha hu hs
  have hρ : 0<ρ := by
    change 0<sum5 h/5
    rw [Field.div_eq_mul_inv]
    exact mul_pos hmean (inv_pos_iff.mpr (by grind))
  have shift (j q : Int) : e (j+5*q)=e j := by
    have aux (j : Int) (k : Nat) : e (j+5*(k:Int))=e j := by
      induction k with
      | zero => change e (j+0)=e j; rw [Int.add_zero]
      | succ k ih =>
        have ee : j+5*((k+1:Nat):Int)=j+5*(k:Int)+5 := by omega
        rw [ee,he5,ih]
    by_cases hq : 0≤q
    · have eq : (q.toNat:Int)=q := by omega
      simpa only [eq] using aux j q.toNat
    · have eq : ((-q).toNat:Int)= -q := by omega
      have hh := aux (j+5*q) (-q).toNat
      rw [eq,show j+5*q+5*(-q)=j by omega] at hh
      exact hh.symm
  have eReduce (j : Int) : e j=e (j%5) := by
    conv => lhs; rw [← Int.emod_add_mul_ediv j 5,shift]
  have hsupp (j : Int) : h j=dot c (w.atIndex j)+ρ := by
    have hrec := recovered_support w h hmode (j%5) (by omega) (by omega)
    change h (j%5)=ρ+dot c (w.atIndex (j%5)) at hrec
    have hh : h j = h (j%5) := congrArg (fun i => (z i).re) (eReduce j)
    rw [hh,phase5_reduce w j,hrec]
    grind
  have chord_dot (j : Int) : dot (a j) (w.atIndex j)=h j ∧
      dot (b j) (w.atIndex j)=h j := by
    have hin : w.atIndex j=z (2*n*j) := by
      change ofPair (P (4*n*j))=ofPair (P (2*n*j+2*n*j))
      rw [show 4*n*j=2*n*j+2*n*j by grind]
    rw [hin]
    exact chord_dot_values P h0 ha hu (2*n*j) (e j)
  refine ⟨c,vertex w ρ c,?_,vertex_rotate w ρ c,vertex_period w ρ c,?_,?_⟩
  · have hh := (convex_support w ρ c hρ hgl hgu hg2 0 0).1 (Or.inl (by decide))
    rw [w.zero] at hh
    have h1 : ∀ x : ComplexPair R, dot x 1=x.re := by
      intro x
      unfold dot
      have he : conj (1:ComplexPair R)=1 := by
        apply ComplexPair.ext
        · rfl
        · change -(0:R)=0; grind
      rw [he,Semiring.mul_one]
    rw [h1,h1] at hh
    simp only [re_sub]
    grind
  · intro j k hj
    exact vertex_distinct w ρ c hρ hgl hgu hg2 hj
  · apply rebuilt_edges_on_chords w ρ c hρ hgl hgu hg2 nw hi a b
    · intro j; exact (chord_dot j).1.trans (hsupp j)
    · intro j; exact (chord_dot j).2.trans (hsupp j)
    · intro j
      change meets (a j) (b j) (a (j+1)) (b (j+1))
      have h2n : 2*n*(j+1)=2*n*j+2*n := by grind
      unfold a b
      rw [h2n]
      apply (cyclic_chords_meet P (10*n) (2*n*j) (2*n) (e j) (e (j+1))
        h0 hN ha hu hs (by omega) (he j).1 (he (j+1)).1 (by omega)
        (by have := (he j).2; omega) (by have := (he (j+1)).2; omega)).mpr
      obtain ⟨h1,h2,h3,h4⟩ := hf j
      exact ⟨h1,h2,h3,by omega⟩


omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_rotated_radial (w : Phase5 R) (nw : ∀ j, norm (w.atIndex j)=1)
    (c q : ComplexPair R) (j : Int) :
    dot (c+w.atIndex j*q) (w.atIndex j)=dot c (w.atIndex j)+q.re := by
  rw [dot_add]
  have hh : w.atIndex j*q*conj (w.atIndex j)=q*(w.atIndex j*conj (w.atIndex j)) := by grind
  unfold dot
  rw [hh,mul_conj,nw]
  change _+ (q*(1:ComplexPair R)).re=_
  rw [Semiring.mul_one]

/-- Converse in the prescribed, outward-oriented chord model: an existing
regular five-cycle with the selected chord incidences satisfies Fourier,
mean, and all inclusive integer chord conditions. -/
theorem geometry_recovers_offsets (P : Int → R × R) (n : Int) (hn : 0<n)
    (h0 : P 0=(1,0)) (hN : P (10*n)=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<10*n → 0<(P j).2)
    (e : Int → Int) (he : ∀ j, 0<e j ∧ e j<5*n)
    (c q : ComplexPair R) (hq : 0<q.re)
    (hseg :
      let w := unitPhase5 P n hn h0 hN ha hu hs
      let v (j : Int) := c+w.atIndex j*q
      ∀ j : Int, onSegment (circleZ P (2*n*j-e j)) (circleZ P (2*n*j+e j)) (v (j-1)) ∧
        onSegment (circleZ P (2*n*j-e j)) (circleZ P (2*n*j+e j)) (v j)) :
    let w := unitPhase5 P n hn h0 hN ha hu hs
    let h (j : Int) := (circleZ P (e j)).re
    (0<sum5 h) ∧ (mode w h 2=0) ∧
      ∀ j, e j-e (j+1)≤2*n ∧ e (j+1)-e j≤2*n ∧
        2*n≤e j+e (j+1) ∧ e j+e (j+1)≤8*n := by
  dsimp only at hseg ⊢
  let w := unitPhase5 P n hn h0 hN ha hu hs
  let h (j : Int) := (circleZ P (e j)).re
  have nw := (unitPhase5_props P n hn h0 hN ha hu hs).1
  have hproj (j : Int) : h j=q.re+dot c (w.atIndex j) := by
    have heq : w.atIndex j=circleZ P (2*n*j) := by
      change ofPair (P (4*n*j))=ofPair (P (2*n*j+2*n*j))
      rw [show 4*n*j=2*n*j+2*n*j by grind]
    have hd := chord_dot_values P h0 ha hu (2*n*j) (e j)
    have ht := segment_preserves_line _ _ _ _ _ hd.1 hd.2 (hseg j).2
    rw [← heq,dot_rotated_radial w nw] at ht
    change _ = h j at ht
    grind
  have sup : ∀ j : Int, 0≤j → j<5 → h j=q.re+dot c (w.atIndex j) :=
    fun j _ _ => hproj j
  have hmean : 0<sum5 h := by
    rw [support_mean w h q.re c sup]
    have hp : (0:R)<5 := by grind
    exact mul_pos hp hq
  have hz : mode w h 2=0 := (mode2_iff_support w h).mpr ⟨q.re,c,sup⟩
  refine ⟨hmean,hz,?_⟩
  intro j
  have h2n : 2*n*(j+1)=2*n*j+2*n := by grind
  have second := (hseg (j+1)).1
  rw [show j+1-1=j by omega,h2n] at second
  have hc := (cyclic_chords_meet P (10*n) (2*n*j) (2*n) (e j) (e (j+1))
      h0 hN ha hu hs (by omega) (he j).1 (he (j+1)).1 (by omega)
      (by have := (he j).2; omega) (by have := (he (j+1)).2; omega)).mp
      ⟨c+w.atIndex j*q,(hseg j).2,second⟩
  rcases hc with ⟨h1,h2,h3,h4⟩
  exact ⟨h1,h2,h3,by omega⟩


theorem chord_offset_unique (P : Int → R × R) (N e f : Int)
    (h0 : P 0=(1,0)) (hN : P N=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<N → 0<(P j).2)
    (he : 0<e) (hf : 0<f) (heN : e+e<N) (hfN : f+f<N)
    (hv : (circleZ P e).re=(circleZ P f).re) : e=f := by
  have hh := OrderedCircle.ordered_unit_phase P N e f h0 hN ha hu hs he heN
    (by omega) (by omega)
  have eq := hh.2.1.mp hv
  omega

theorem canonical_normal_residue (i n : Int) (hn : 0<n) :
    ∃ s : Int, 0≤s ∧ s<2*n ∧ (2*n)∣(i-s) ∧
      ∀ t : Int, 0≤t → t<2*n → (2*n)∣(i-t) → t=s := by
  let d := 2*n
  have hd : 0<d := by dsimp [d]; omega
  have hdn : d≠0 := by omega
  let s := i%d
  have s0 : 0≤s := Int.emod_nonneg i hdn
  have s1 : s<d := Int.emod_lt_of_pos i hd
  have he : s+d*(i/d)=i := Int.emod_add_mul_ediv i d
  refine ⟨s,s0,s1,⟨i/d,?_⟩,?_⟩
  · change i-s=d*(i/d)
    omega
  · intro t ht0 htD hh
    obtain ⟨q,hq⟩ := hh
    have h' : i=t+d*q := by
      have hq' : i-t=d*q := hq
      omega
    have hmod : (t+d*q)%d=t := by
      rw [Int.add_emod t (d*q),Int.mul_emod]
      simp only [Int.emod_self,Int.zero_mul,Int.zero_emod,Int.add_zero]
      rw [Int.emod_eq_of_lt ht0 htD,Int.emod_eq_of_lt ht0 htD]
    change t=i%d
    exact (congrArg (·%d) h').trans hmod |>.symm

end A401089.SupportGeometry
