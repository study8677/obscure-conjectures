import EquilateralDirections

namespace A238822.PolygonChords

open Lean.Grind Std A401089 A401089.ComplexPair A401089.SupportGeometry
open A401089.SupportFourier A401089.UnlabelledChords
open A238822.TriangleGeometry A238822.EquilateralDirections

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n : Int}

theorem phase_eq_iff (P : Phase R n) (hn : 0<n) (i j : Int) :
    phaseZ P i=phaseZ P j ↔ (6*n)∣(i-j) := by
  have hM : P.point (3*n+(3*n))=(-1,0) := by
    rw [show 3*n+(3*n)=6*n by omega]; exact P.antipode
  have H := circleZ_eq_iff_div P.point (3*n) i j (by omega) P.zero hM P.add P.unit
    (fun u u0 uB => P.positive u u0 (by omega))
  rwa [show 2*(3*n)=6*n by omega] at H

theorem multiply_shift (P : Phase R n) (hn : 0<n) (i r k : Int) (x : ComplexPair R) :
    onChord P (i+(6*n)*k) r x ↔ onChord P i r x := by
  have e (j : Int) : phaseZ P (j+(6*n)*k)=phaseZ P j := (phase_eq_iff P hn _ _).2 ⟨k,by grind⟩
  unfold onChord
  rw [show i+6*n*k-r=(i-r)+6*n*k by grind,e,
      show i+6*n*k+r=(i+r)+6*n*k by grind,e]

theorem reverse_chord (P : Phase R n) (i r : Int) (x : ComplexPair R) :
    onChord P (i+3*n) (3*n-r) x ↔ onChord P i r x := by
  have hM : P.point (3*n+(3*n))=(-1,0) := by
    rw [show 3*n+(3*n)=6*n by omega]; exact P.antipode
  have ⟨h1,h2,_,_⟩ := flip_chord P.point (3*n) i r hM P.add
  have e1 : phaseZ P (i+3*n-(3*n-r))=phaseZ P (i+r) := h1
  have e2 : phaseZ P (i+3*n+(3*n-r))=phaseZ P (i-r) := h2
  unfold onChord
  rw [e1,e2]
  exact ⟨onSegment_swap _ _ _,onSegment_swap _ _ _⟩

theorem chord_representative (P : Phase R n) (hn : 0<n) (ne : n%2=0)
    (i j r : Int) (hd : (3*n)∣(i-j)) (r0 : 0<r) (rB : r<3*n) (hp : i%2=r%2) :
    ∃ s : Int, 0<s ∧ s<3*n ∧ j%2=s%2 ∧ ∀ x : ComplexPair R,
      onChord P i r x ↔ onChord P j s x := by
  obtain ⟨k,hk⟩ := hd
  have he (u : Int) : (3*n)*u%2=0 := by
    have hmod := Int.mul_emod (3*n) u 2
    have hmn : (3*n)%2=0 := by omega
    rw [hmn] at hmod
    simpa using hmod
  have hP : i%2=j%2 := by
    have hE := he k
    have hh : i=j+3*n*k := by omega
    omega
  by_cases k0 : k%2=0
  · have kE : k=2*(k/2) := by omega
    have hEq : i=j+(6*n)*(k/2) := by calc
      i = j+(3*n)*k := by omega
      _ = j+(6*n)*(k/2) := by
        have hk := congrArg (fun a : Int => (3*n)*a) kE
        grind
    exact ⟨r,r0,rB,by omega,fun x => by rw [hEq,multiply_shift P hn]⟩
  · have kE : k=2*(k/2)+1 := by omega
    have hEq : i=j+3*n+(6*n)*(k/2) := by calc
      i = j+(3*n)*k := by omega
      _ = _ := by
        have hk := congrArg (fun a : Int => (3*n)*a) kE
        grind
    exact ⟨3*n-r,by omega,by omega,by omega,fun x => by
      have H := reverse_chord P j (3*n-r) x
      rw [show 3*n-(3*n-r)=r by omega] at H
      rw [hEq,multiply_shift P hn]
      exact H⟩

def PolygonSide (P : Phase R n) (a b : ComplexPair R) : Prop :=
  ∃ u v : Int, 0≤u ∧ u<v ∧ v<3*n ∧
    onSegment (phaseZ P (2*u)) (phaseZ P (2*v)) a ∧
    onSegment (phaseZ P (2*u)) (phaseZ P (2*v)) b

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem polygonSide_symm (P : Phase R n) (a b : ComplexPair R) :
    PolygonSide P a b → PolygonSide P b a := by
  rintro ⟨u,v,u0,uv,vB,ha,hb⟩
  exact ⟨u,v,u0,uv,vB,hb,ha⟩

theorem polygonSide_by_chord (P : Phase R n) (hn : 0<n) (a b : ComplexPair R) :
    PolygonSide P a b ↔ ∃ i r : Int, 0<r ∧ r<3*n ∧ i%2=r%2 ∧
      onChord P i r a ∧ onChord P i r b := by
  constructor
  · rintro ⟨u,v,u0,uv,vB,ha,hb⟩
    refine ⟨u+v,v-u,by omega,by omega,by omega,?_,?_⟩
    all_goals unfold onChord; rwa [show u+v-(v-u)=2*u by omega,show u+v+(v-u)=2*v by omega]
  · rintro ⟨i,r,r0,rB,hp,ha,hb⟩
    obtain ⟨u,v,hu,hv,hvu⟩ := A238822Even.OrderedChordPairs.endpoints_integral i r hp
    unfold onChord at ha hb
    rw [hu,hv] at ha hb
    let U := u%(3*n)
    let V := v%(3*n)
    have mpos : 0<3*n := by omega
    have hU : 0≤U ∧ U<3*n := ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ mpos⟩
    have hV : 0≤V ∧ V<3*n := ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ mpos⟩
    have eq (j : Int) : phaseZ P (2*j)=phaseZ P (2*(j%(3*n))) := by
      apply (phase_eq_iff P hn _ _).2
      exact ⟨j/(3*n),by have hh := Int.emod_add_mul_ediv j (3*n); grind⟩
    rw [eq u,eq v] at ha hb
    have hne : U≠V := by
      intro e
      have hru := Int.emod_add_mul_ediv u (3*n)
      have hrv := Int.emod_add_mul_ediv v (3*n)
      change U+3*n*(u/(3*n))=u at hru
      change V+3*n*(v/(3*n))=v at hrv
      have hR : r=3*n*(v/(3*n)-u/(3*n)) := by grind
      let k := v/(3*n)-u/(3*n)
      change r=(3*n)*k at hR
      by_cases hk : k≤0
      · have hL := Int.mul_le_mul_of_nonneg_left hk (show 0≤3*n by omega)
        omega
      · have hL := Int.mul_le_mul_of_nonneg_left (show 1≤k by omega) (show 0≤3*n by omega)
        omega
    by_cases hUV : U<V
    · exact ⟨U,V,hU.1,hUV,hV.2,ha,hb⟩
    · exact ⟨V,U,hV.1,by omega,hU.2,onSegment_swap _ _ _ ha,onSegment_swap _ _ _ hb⟩

theorem same_chord_axis (P : Phase R n) (hn : 0<n) (i j r s : Int)
    (a b : ComplexPair R) (hne : a≠b)
    (hia : onChord P i r a) (hib : onChord P i r b)
    (hja : onChord P j s a) (hjb : onChord P j s b) :
    (3*n)∣(i-j) := by
  have hz : a-b≠0 := by intro e; exact hne (by grind)
  have hI : dot (a-b) (phaseZ P i)=0 := by
    rw [dot_sub,segment_dot P i r a hia,segment_dot P i r b hib]
    grind
  have hJ : dot (a-b) (phaseZ P j)=0 := by
    rw [dot_sub,segment_dot P j s a hja,segment_dot P j s b hjb]
    grind
  have par := normals_parallel _ _ _ hz (phaseZ_unit P i) (phaseZ_unit P j) hI hJ
  rcases par with eq|neg
  · obtain ⟨k,hk⟩ := (phase_eq_iff P hn j i).1 eq
    exact ⟨-2*k,by grind⟩
  · rw [← phase_half P i] at neg
    obtain ⟨k,hk⟩ := (phase_eq_iff P hn j (i+3*n)).1 neg
    exact ⟨-2*k-1,by grind⟩

theorem same_normal_same_radius (P : Phase R n) (i r s : Int)
    (r0 : 0<r) (rB : r<3*n) (s0 : 0<s) (sB : s<3*n)
    (x : ComplexPair R) (hx : onChord P i r x) (hy : onChord P i s x) : r=s := by
  have eq := (segment_dot P i r x hx).symm.trans (segment_dot P i s x hy)
  exact chord_offset_unique P.point (6*n) r s P.zero P.antipode P.add P.unit P.positive
    r0 s0 (by omega) (by omega) eq

end A238822.PolygonChords
