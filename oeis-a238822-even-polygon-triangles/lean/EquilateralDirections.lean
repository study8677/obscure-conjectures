import TriangleGeometry

namespace A238822.EquilateralDirections

open Lean.Grind Std A401089 A401089.ComplexPair
open A401089.SupportGeometry A401089.SupportFourier A401089.UnlabelledChords
open A238822.EquilateralFrame A238822.TriangleGeometry
attribute [local instance] Ring.intCast Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n : Int}

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_perp_coords (x p : ComplexPair R) (hp : norm p=1) (hx : dot x p=0) :
    let a := x.im*p.re-x.re*p.im
    x.re = -a*p.im ∧ x.im = a*p.re := by
  rw [norm_components] at hp
  rw [dot_formula] at hx
  dsimp only
  constructor
  · calc
      x.re = x.re*(p.re*p.re+p.im*p.im) := by rw [hp]; grind
      _ = (x.re*p.re+x.im*p.im)*p.re - (x.im*p.re-x.re*p.im)*p.im := by grind
      _ = _ := by rw [hx]; grind
  · calc
      x.im = x.im*(p.re*p.re+p.im*p.im) := by rw [hp]; grind
      _ = (x.re*p.re+x.im*p.im)*p.im + (x.im*p.re-x.re*p.im)*p.re := by grind
      _ = _ := by rw [hx]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem dot_perp_square (x y p q : ComplexPair R) (hp : norm p=1) (hq : norm q=1)
    (hx : dot x p=0) (hy : dot y q=0) :
    dot x y*dot x y = norm x*norm y*(dot p q*dot p q) := by
  let a := x.im*p.re-x.re*p.im
  let b := y.im*q.re-y.re*q.im
  obtain ⟨hxr,hxi⟩ : x.re = -a*p.im ∧ x.im = a*p.re := dot_perp_coords x p hp hx
  obtain ⟨hyr,hyi⟩ : y.re = -b*q.im ∧ y.im = b*q.re := dot_perp_coords y q hq hy
  rw [norm_components] at hp hq
  have dx : norm x = a*a := by
    rw [norm_components,hxr,hxi]
    calc
      _ = a*a*(p.re*p.re+p.im*p.im) := by grind
      _ = _ := by rw [hp]; grind
  have dy : norm y = b*b := by
    rw [norm_components,hyr,hyi]
    calc
      _ = b*b*(q.re*q.re+q.im*q.im) := by grind
      _ = _ := by rw [hq]; grind
  have he : dot x y = a*b*dot p q := by
    rw [dot_formula,dot_formula,hxr,hxi,hyr,hyi]
    grind
  rw [dx,dy,he]
  grind

theorem equilateral_angle (a c d p q : ComplexPair R) (h : Equilateral a c d)
    (hp : norm p=1) (hq : norm q=1)
    (h1 : dot a p=dot c p) (h2 : dot c q=dot d q) :
    4*(dot p q*dot p q)=1 := by
  obtain ⟨hne,hac,hcd⟩ := h
  let x := a-c
  let y := c-d
  let z := d-a
  have hx : dot x p=0 := by rw [show x=a-c by rfl,dot_sub,h1]; grind
  have hy : dot y q=0 := by rw [show y=c-d by rfl,dot_sub,h2]; grind
  have hes : x+y = -z := by dsimp [x,y,z]; grind
  have hnxy : norm (x+y) = norm x+norm y+2*dot x y := by
    simp only [norm_components,re_add,im_add,dot_formula]
    grind
  have hn : norm (-z) = norm z := by
    rw [norm_components,norm_components]
    change (-z.re)*(-z.re)+(-z.im)*(-z.im)=_
    grind
  change norm x=norm y at hac
  change norm y=norm z at hcd
  rw [hes,hn,← hcd,← hac] at hnxy
  have hl : 2*dot x y = -norm x := by grind
  have hh := dot_perp_square x y p q hp hq hx hy
  rw [← hac] at hh
  have he : norm x*norm x = (norm x*norm x)*(4*(dot p q*dot p q)) := by
    calc
      _ = (2*dot x y)*(2*dot x y) := by rw [hl]; grind
      _ = 4*(dot x y*dot x y) := by grind
      _ = _ := by rw [hh]; grind
  have hnx : norm x≠0 := by
    intro h
    have h0 := zero_of_norm_zero _ h
    exact hne (by dsimp [x] at h0; grind)
  have key : (norm x*norm x)*(1-4*(dot p q*dot p q))=0 := by grind
  grind

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem phase_half (P : Phase R n) (i : Int) :
    phaseZ P (i+3*n)= -phaseZ P i := by
  have hM : P.point (3*n+(3*n))=(-1,0) := by
    rw [show 3*n+(3*n)=6*n by omega]; exact P.antipode
  exact half_turn_circleZ P.point (3*n) i hM P.add

theorem cosine_square_axes (P : Phase R n) (hn : 0<n) (j : Int)
    (hs : 4*((phaseZ P j).re*(phaseZ P j).re)=1) :
    (3*n)∣(j-2*n) ∨ (3*n)∣(j+2*n) := by
  obtain ⟨b,hb,hB,hp,hm⟩ := thirds P hn
  let z := phaseZ P j
  change 4*(z.re*z.re)=1 at hs
  have hnz : z.re*z.re+z.im*z.im=1 := phaseZ_unit P j
  have eqr : (2*z.re-1)*(2*z.re+1)=0 := by grind
  have eqi : (z.im-b)*(z.im+b)=0 := by grind
  have ht : (2:R)*(1/2)=1 := by grind [Field.div_eq_mul_inv, Field.mul_inv_cancel]
  have ER : z.re= -(1/2) ∨ z.re=1/2 := by grind
  have EI : z.im=b ∨ z.im= -b := by grind
  have coord : z=unit₁ b ∨ z=unit₂ b ∨ z= -(unit₁ b) ∨ z= -(unit₂ b) := by
    rcases ER with hr|hr <;> rcases EI with hi|hi
    · exact Or.inl (ext hr hi)
    · exact Or.inr (Or.inl (ext hr hi))
    · refine Or.inr (Or.inr (Or.inr (ext ?_ ?_)))
      · change z.re= -(-(1/2)); grind
      · change z.im= -(-b); grind
    · refine Or.inr (Or.inr (Or.inl (ext ?_ ?_)))
      · change z.re= -(-(1/2)); grind
      · exact hi
  have div (i : Int) (h : z=phaseZ P i) : (6*n)∣(j-i) := by
    have hM : P.point (3*n+(3*n))=(-1,0) := by
      rw [show 3*n+(3*n)=6*n by omega]; exact P.antipode
    have eq := (circleZ_eq_iff_div P.point (3*n) j i (by omega) P.zero hM P.add P.unit
      (fun u u0 uB => P.positive u u0 (by omega))).1 h
    rwa [show 2*(3*n)=6*n by omega] at eq
  have double_to_half (i : Int) (h : (6*n)∣i) : (3*n)∣i := by
    obtain ⟨m,hmul⟩ := h
    exact ⟨2*m,by rw [hmul]; grind⟩
  rcases coord with h|h|h|h
  · left
    exact double_to_half _ (div (2*n) (h.trans hp.symm))
  · right
    have dd := double_to_half _ (div (-2*n) (h.trans hm.symm))
    rwa [show j-(-2*n)=j+2*n by omega] at dd
  · left
    have eq : z=phaseZ P (2*n+3*n) := by rw [phase_half,hp]; exact h
    obtain ⟨m,hmul⟩ := div _ eq
    exact ⟨2*m+1,by grind⟩
  · right
    have eq : z=phaseZ P (-2*n+3*n) := by rw [phase_half,hm]; exact h
    obtain ⟨m,hmul⟩ := div _ eq
    exact ⟨2*m+1,by grind⟩

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem phase_dot (P : Phase R n) (i j : Int) :
    dot (phaseZ P i) (phaseZ P j)=(phaseZ P (i-j)).re := by
  unfold dot
  rw [phaseZ_conj,← phaseZ_add,show i+ -j=i-j by omega]

theorem triangle_adjacent_axes (P : Phase R n) (hn : 0<n) (i j : Int)
    (a c d : ComplexPair R) (he : Equilateral a c d)
    (h1 : dot a (phaseZ P i)=dot c (phaseZ P i))
    (h2 : dot c (phaseZ P j)=dot d (phaseZ P j)) :
    (3*n)∣(j-i-2*n) ∨ (3*n)∣(j-i+2*n) := by
  have h := equilateral_angle a c d _ _ he (phaseZ_unit P i) (phaseZ_unit P j) h1 h2
  rw [dot_symm,phase_dot] at h
  exact cosine_square_axes P hn (j-i) h

end A238822.EquilateralDirections
