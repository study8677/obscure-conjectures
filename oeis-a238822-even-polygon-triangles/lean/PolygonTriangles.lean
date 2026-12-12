import PolygonChords
import AxisCatalogue

namespace A238822.PolygonTriangles

open Lean.Grind Std A401089 A401089.ComplexPair A238822.EquilateralFrame
open A238822.TriangleGeometry A238822.EquilateralDirections A238822.PolygonChords A238822.AxisCatalogue

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n : Int}

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sqDist_flip (a b : ComplexPair R) : sqDist a b=sqDist b a := by
  simp only [sqDist,norm_components,re_sub,im_sub]
  grind

theorem nondeg (a c d : ComplexPair R) (h : Equilateral a c d) :
    a≠c ∧ c≠d ∧ d≠a := by
  have zero_dist_iff (x y : ComplexPair R) : sqDist x y=0 ↔ x=y := by
    constructor
    · intro e
      have e' := zero_of_norm_zero _ e
      grind
    · intro e
      subst y
      simp only [sqDist,norm_components,re_sub,im_sub]
      grind
  obtain ⟨hne,h1,h2⟩ := h
  have hh : sqDist a c≠0 := fun e => hne ((zero_dist_iff _ _).1 e)
  refine ⟨hne,?_,?_⟩
  · intro eq
    exact hh (h1.trans ((zero_dist_iff _ _).2 eq))
  · intro eq
    exact hh (h1.trans (h2.trans ((zero_dist_iff _ _).2 eq)))

theorem eq_cycle (a c d : ComplexPair R) (h : Equilateral a c d) : Equilateral c d a :=
  ⟨(nondeg a c d h).2.1,h.2.2,(h.2.1.trans h.2.2).symm⟩

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem eq_swap (a c d : ComplexPair R) (h : Equilateral a c d) : Equilateral c a d := by
  refine ⟨Ne.symm h.1,?_,?_⟩
  · rw [sqDist_flip c a,sqDist_flip a d]
    exact h.2.1.trans h.2.2
  · rw [sqDist_flip a d,sqDist_flip d c]
    exact h.2.2.symm

def PolygonTriangle (P : Phase R n) (a c d : ComplexPair R) : Prop :=
  Equilateral a c d ∧ PolygonSide P a c ∧ PolygonSide P c d ∧ PolygonSide P d a

def EdgeAt (P : Phase R n) (i : Int) (a c : ComplexPair R) : Prop :=
  ∃ r : Int, 0<r ∧ r<3*n ∧ i%2=r%2 ∧ onChord P i r a ∧ onChord P i r c

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem edge_swap (P : Phase R n) (i : Int) (a c : ComplexPair R) (h : EdgeAt P i a c) :
    EdgeAt P i c a := by
  obtain ⟨r,r0,rB,hp,ha,hc⟩ := h
  exact ⟨r,r0,rB,hp,hc,ha⟩

theorem edge_remap (P : Phase R n) (hn : 0<n) (ne : n%2=0) (i j : Int)
    (hij : SameAxis n i j) (a c : ComplexPair R) (h : EdgeAt P i a c) :
    EdgeAt P j a c := by
  obtain ⟨r,r0,rB,hp,ha,hc⟩ := h
  obtain ⟨s,s0,sB,hsp,h⟩ := chord_representative P hn ne i j r hij r0 rB hp
  exact ⟨s,s0,sB,hsp,(h a).1 ha,(h c).1 hc⟩

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
def VertexPerm (a c d x y z : ComplexPair R) : Prop :=
  (x=a ∧ y=c ∧ z=d) ∨ (x=a ∧ y=d ∧ z=c) ∨
  (x=c ∧ y=a ∧ z=d) ∨ (x=c ∧ y=d ∧ z=a) ∨
  (x=d ∧ y=a ∧ z=c) ∨ (x=d ∧ y=c ∧ z=a)

def CanonicalFor (P : Phase R n) (a c d : ComplexPair R) (i r s t : Int) : Prop :=
  0≤i ∧ i<n ∧ (0<r ∧ r<3*n ∧ i%2=r%2) ∧
  (0<s ∧ s<3*n ∧ i%2=s%2) ∧ (0<t ∧ t<3*n ∧ i%2=t%2) ∧
  ∃ x y z : ComplexPair R, VertexPerm a c d x y z ∧ ChordTriangle P i r s t x y z

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem canonical_build (P : Phase R n) (i : Int) (ib : 0≤i ∧ i<n)
    (a c d x y z : ComplexPair R) (vp : VertexPerm a c d x y z) (e : Equilateral x y z)
    (h0 : EdgeAt P i y z) (h1 : EdgeAt P (i+2*n) z x) (h2 : EdgeAt P (i+4*n) x y) :
    ∃ r s t, CanonicalFor P a c d i r s t := by
  obtain ⟨r,r0,rB,rp,yr,zr⟩ := h0
  obtain ⟨s,s0,sB,sp,zs,xs⟩ := h1
  obtain ⟨t,t0,tB,tp,xt,yt⟩ := h2
  exact ⟨r,s,t,ib.1,ib.2,⟨r0,rB,rp⟩,⟨s0,sB,by omega⟩,⟨t0,tB,by omega⟩,
    x,y,z,vp,e,⟨xs,xt⟩,⟨yt,yr⟩,⟨zr,zs⟩⟩

theorem canonical_exists (P : Phase R n) (hn : 0<n) (ne : n%2=0) (a c d : ComplexPair R)
    (h : PolygonTriangle P a c d) :
    ∃ i r s t, CanonicalFor P a c d i r s t := by
  obtain ⟨he,h0,h1,h2⟩ := h
  obtain ⟨i,hi⟩ : ∃ i, EdgeAt P i a c := (polygonSide_by_chord P hn a c).1 h0
  obtain ⟨j,hj⟩ : ∃ j, EdgeAt P j c d := (polygonSide_by_chord P hn c d).1 h1
  obtain ⟨k,hk⟩ : ∃ k, EdgeAt P k d a := (polygonSide_by_chord P hn d a).1 h2
  have dotEq (u : Int) (x y : ComplexPair R) (h : EdgeAt P u x y) :
      SupportFourier.dot x (phaseZ P u)=SupportFourier.dot y (phaseZ P u) := by
    obtain ⟨r,_,_,_,hx,hy⟩ := h
    exact (segment_dot P u r x hx).trans (segment_dot P u r y hy).symm
  have ha := dotEq i a c hi
  have hc := dotEq j c d hj
  have hd := dotEq k d a hk
  have e1 := eq_cycle a c d he
  have e2 := eq_cycle c d a e1
  have axes := three_slots hn (triangle_adjacent_axes P hn i j a c d he ha hc)
    (triangle_adjacent_axes P hn j k c d a e1 hc hd)
    (triangle_adjacent_axes P hn k i d a c e2 hd ha)
  let l := i%n
  have lb : 0≤l ∧ l<n := ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hn⟩
  have build := canonical_build P l lb a c d
  have remap (u w : Int) (x y : ComplexPair R) (hh : EdgeAt P u x y)
      (ax : SameAxis n u (slots n l w)) : EdgeAt P (slots n l w) x y :=
    edge_remap P hn ne u _ ax x y hh
  have s0 : slots n l 0=l := by unfold slots; omega
  have s1 : slots n l 1=l+2*n := by unfold slots; omega
  have s2 : slots n l 2=l+4*n := by unfold slots; omega
  have sw := edge_swap P
  rcases axes with ⟨I,J,K⟩|⟨I,J,K⟩|⟨I,J,K⟩|⟨I,J,K⟩|⟨I,J,K⟩|⟨I,J,K⟩
  all_goals
    change SameAxis n i (slots n l _) at I
    change SameAxis n j (slots n l _) at J
    change SameAxis n k (slots n l _) at K
    have E0 := remap i _ a c hi I
    have E1 := remap j _ c d hj J
    have E2 := remap k _ d a hk K
    simp only [s0,s1,s2] at E0 E1 E2
    refine ⟨l,?_⟩
  · exact build d a c (by simp [VertexPerm]) e2 E0 E1 E2
  · exact build d c a (by simp [VertexPerm]) (eq_swap c d a e1)
      (sw _ _ _ E0) (sw _ _ _ E2) (sw _ _ _ E1)
  · exact build a d c (by simp [VertexPerm]) (eq_swap d a c e2)
      (sw _ _ _ E1) (sw _ _ _ E0) (sw _ _ _ E2)
  · exact build c d a (by simp [VertexPerm]) e1 E2 E0 E1
  · exact build a c d (by simp [VertexPerm]) he E1 E2 E0
  · exact build c a d (by simp [VertexPerm]) (eq_swap a c d he)
      (sw _ _ _ E2) (sw _ _ _ E1) (sw _ _ _ E0)

theorem chordTriangle_polygon (P : Phase R n) (hn : 0<n) (i r s t : Int)
    (a c d : ComplexPair R) (h : ChordTriangle P i r s t a c d)
    (hr : 0<r ∧ r<3*n ∧ i%2=r%2)
    (hs : 0<s ∧ s<3*n ∧ i%2=s%2)
    (ht : 0<t ∧ t<3*n ∧ i%2=t%2) : PolygonTriangle P a c d := by
  obtain ⟨e,⟨as_,at_⟩,⟨ct,cr⟩,⟨dr,ds⟩⟩ := h
  exact ⟨e,(polygonSide_by_chord P hn _ _).2 ⟨i+4*n,t,ht.1,ht.2.1,by omega,at_,ct⟩,
    (polygonSide_by_chord P hn _ _).2 ⟨i,r,hr.1,hr.2.1,hr.2.2,cr,dr⟩,
    (polygonSide_by_chord P hn _ _).2 ⟨i+2*n,s,hs.1,hs.2.1,by omega,ds,as_⟩⟩

theorem code_injective (P : Phase R n) (hn : 0<n)
    (i j r s t r' s' t' : Int) (a c d x y z : ComplexPair R)
    (ib : 0≤i ∧ i<n) (jb : 0≤j ∧ j<n)
    (rb : 0<r ∧ r<3*n) (sb : 0<s ∧ s<3*n) (tb : 0<t ∧ t<3*n)
    (rb' : 0<r' ∧ r'<3*n) (sb' : 0<s' ∧ s'<3*n) (tb' : 0<t' ∧ t'<3*n)
    (h : ChordTriangle P i r s t a c d) (h' : ChordTriangle P j r' s' t' x y z)
    (hp : VertexPerm a c d x y z) : i=j ∧ r=r' ∧ s=s' ∧ t=t' := by
  have cmp (u v : Int) (ub : 0≤u ∧ u≤2) (vb : 0≤v ∧ v≤2) (m p : Int)
      (e f : ComplexPair R) (ef : e≠f)
      (hx : onChord P (slots n i u) m e) (hy : onChord P (slots n i u) m f)
      (hx' : onChord P (slots n j v) p e) (hy' : onChord P (slots n j v) p f) :
      i=j ∧ u=v :=
    slot_unique hn ib jb ub vb (same_chord_axis P hn _ _ m p e f ef hx hy hx' hy')
  obtain ⟨E,⟨as_,at_⟩,⟨ct,cr⟩,⟨dr,ds⟩⟩ := h
  obtain ⟨_,⟨xs,xt⟩,⟨yt,yr⟩,⟨zr,zs⟩⟩ := h'
  obtain ⟨hac,hcd,hda⟩ := nondeg a c d E
  have S (k : Int) : slots n k 0=k ∧ slots n k 1=k+2*n ∧ slots n k 2=k+4*n := by
    unfold slots; omega
  have c00 := cmp 0 0 (by omega) (by omega)
  have c01 := cmp 0 1 (by omega) (by omega)
  have c02 := cmp 0 2 (by omega) (by omega)
  have c12 := cmp 1 2 (by omega) (by omega)
  rw [(S i).1,(S j).1] at c00
  rw [(S i).1,(S j).2.1] at c01
  rw [(S i).1,(S j).2.2] at c02
  rw [(S i).2.1,(S j).2.2] at c12
  rcases hp with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have eq := (c00 r r' _ _ hcd cr dr yr zr).1
    subst j
    exact ⟨rfl,same_normal_same_radius P i r r' rb.1 rb.2 rb'.1 rb'.2 _ cr yr,
      same_normal_same_radius P (i+2*n) s s' sb.1 sb.2 sb'.1 sb'.2 _ ds zs,
      same_normal_same_radius P (i+4*n) t t' tb.1 tb.2 tb'.1 tb'.2 _ at_ xt⟩
  · have N := (c12 s t' _ _ hda ds as_ yt xt).2
    omega
  · have N := (c01 r s' _ _ hcd cr dr xs zs).2
    omega
  · have N := (c02 r t' _ _ hcd cr dr xt yt).2
    omega
  · have N := (c01 r s' _ _ hcd cr dr zs xs).2
    omega
  · have N := (c02 r t' _ _ hcd cr dr yt xt).2
    omega

end A238822.PolygonTriangles
