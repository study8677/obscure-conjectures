import RealizedIndexedCount
import UnlabelledChords

namespace EquilateralChord.NormalizeTriangle
open Lean.Grind Std A401089 ComplexPair SupportGeometry SupportFourier EvenChordGeometry
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem unit_normal_components (P : Int → R × R) (k : Nat) (hk : 0<k)
    (h0 : P 0=(1,0)) (hN : P (12*(k:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<12*(k:Int) → 0<(P j).2) :
    let u := circleZ P (4*(k:Int))
    2*u.re= -1 ∧ 0<u.im ∧ (2*u.im)^2=3 ∧
      circleZ P (8*(k:Int))=conj u := by
  dsimp only
  let u := circleZ P (4*(k:Int))
  change 2*u.re= -1 ∧ 0<u.im ∧ (2*u.im)^2=3 ∧ circleZ P (8*(k:Int))=conj u
  have c : circleZ P (8*(k:Int))=conj u := by
    dsimp [u]
    rw [circleZ_conj P h0 ha hu,show 8*(k:Int)= -(4*(k:Int))+12*(k:Int) by omega,
      circleZ_period P k _ h0 hN ha]
  have H := normal_third P k 0 hk h0 hN ha hs
  simp only [Int.natCast_zero,Int.zero_add] at H
  change circleZ P 0+u+circleZ P (8*(k:Int))=0 at H
  have z : circleZ P 0=real (1:R) := by unfold circleZ; simp [h0]; rfl
  rw [c,z] at H
  have E := congrArg ComplexPair.re H
  simp only [re_add,re_real,re_conj] at E
  change 1+u.re+u.re=(0:R) at E
  have I : 0<u.im := by
    change 0<(P (4*(k:Int)+4*(k:Int))).2
    exact hs _ (by omega) (by omega)
  have M : u.re*u.re+u.im*u.im=1 := hu _
  refine ⟨by grind,I,?_,c⟩
  have e : (2*u.re)^2=1 := by grind
  grind


theorem normal_equations (P : Int → R × R) (k : Nat) (s : Int)
    (p : ComplexPair R) (a b c : R) (hk : 0<k)
    (h0 : P 0=(1,0)) (hN : P (12*(k:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<12*(k:Int) → 0<(P j).2) :
    let q := conj (circleZ P s)*p
    let t := 2*(circleZ P (4*(k:Int))).im
    (dot p (circleZ P s)=a ↔ q.re=a) ∧
    (dot p (circleZ P (s+4*(k:Int)))=b ↔ -q.re+t*q.im=2*b) ∧
    (dot p (circleZ P (s+8*(k:Int)))=c ↔ -q.re-t*q.im=2*c) := by
  dsimp only
  let u := circleZ P s
  let v := circleZ P (4*(k:Int))
  let q := conj u*p
  have U : norm u=1 := hu _
  have I : conj u*u=1 := by
    rw [show conj u*u=u*conj u by grind,mul_conj,U]
    rfl
  have A : dot p u=q.re := by
    have d := UnlabelledChords.dot_rotate (conj u) p u (by rwa [UnlabelledChords.norm_conj])
    rw [I] at d
    rw [←d]
    change dot q (real (1:R))=q.re
    simp only [UnlabelledChords.dot_formula,re_real,im_real]
    grind
  have B (j : Int) : dot p (circleZ P (s+j))=dot q (circleZ P j) := by
    have d := UnlabelledChords.dot_rotate (conj u) p (circleZ P (s+j))
      (by rwa [UnlabelledChords.norm_conj])
    rw [circleZ_add P ha] at d
    change dot q (conj u*(u*circleZ P j))=dot p (u*circleZ P j) at d
    rw [←Semiring.mul_assoc,I,Semiring.one_mul] at d
    rw [circleZ_add P ha]
    exact d.symm
  obtain ⟨V,J,K,C⟩ := unit_normal_components P k hk h0 hN ha hu hs
  have two : (2:R)≠0 := by grind
  change (dot p u=a ↔ q.re=a) ∧
    (dot p (circleZ P (s+4*(k:Int)))=b ↔ -q.re+(2*v.im)*q.im=2*b) ∧
    (dot p (circleZ P (s+8*(k:Int)))=c ↔ -q.re-(2*v.im)*q.im=2*c)
  rw [A,B,B,C]
  simp only [UnlabelledChords.dot_formula,re_conj,im_conj]
  change 2*v.re= -1 at V
  grind


/-- Once a nonzero side has been divided out, the two possible third
vertices of a unit equilateral triangle are the negatives of the 120°
normal and its conjugate. -/
theorem equal_normalized_third (v u : ComplexPair R)
    (hv : norm v=1) (hd : norm (v-real (1:R))=1)
    (hu : norm u=1) (hRe : 2*u.re= -1) :
    v= -u ∨ v= -(conj u) := by
  have A : v.re*v.re+v.im*v.im=1 := hv
  have B : (v.re-1)*(v.re-1)+v.im*v.im=1 := by
    simp only [norm,OrderedCircle.normSq,re_sub,im_sub,re_real,im_real] at hd
    grind
  have C : u.re*u.re+u.im*u.im=1 := hu
  have two : (2:R)≠0 := by grind
  have D : v.re= -u.re := by grind
  have E : v.im*v.im=u.im*u.im := by rw [D] at A; grind
  have F : (v.im-u.im)*(v.im+u.im)=0 := by grind
  have uv : v.im= -u.im ∨ v.im=u.im := by grind
  rcases uv with h|h
  · exact Or.inl (ComplexPair.ext D h)
  · refine Or.inr (ComplexPair.ext D ?_)
    change v.im= -(-u.im)
    grind


theorem equilateral_side_ratio (a b q u : ComplexPair R) (inverse : q*a=1)
    (hb : norm b=norm a) (hd : norm (b-a)=norm a)
    (hu : norm u=1) (hre : 2*u.re= -1) :
    b=a*(-u) ∨ b=a*(-conj u) := by
  have A : norm q*norm a=1 := by
    rw [←norm_prod,inverse]
    change (1:R)*1+0*0=1
    grind
  have B : norm (q*b)=1 := by rw [norm_prod,hb,A]
  have M : q*b-real (1:R)=q*(b-a) := by
    change q*b-1=q*(b-a)
    rw [←inverse]
    grind
  have D : norm (q*b-real (1:R))=1 := by rw [M,norm_prod,hd,A]
  have I : a*q=1 := by grind
  rcases equal_normalized_third (q*b) u B D hu hre with E|E
  · exact Or.inl (by rw [←E,←Semiring.mul_assoc,I,Semiring.one_mul])
  · exact Or.inr (by rw [←E,←Semiring.mul_assoc,I,Semiring.one_mul])

end EquilateralChord.NormalizeTriangle
