import Lean
import UnlabelledChords

namespace A359009.AnchorIntersections

open Lean.Grind Std A401089 ComplexPair SupportFourier UnlabelledChords
attribute [local instance] Ring.intCast Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
def OnDiameter (a b x : ComplexPair R) : Prop := dot (x-a) (x-b)=0

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
def twiceMeet (a b v : ComplexPair R) : ComplexPair R :=
  a+b-(b-a)*v*conj a

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem circle_residual (a b y : ComplexPair R) :
    dot (y-(a+a)) (y-(b+b)) = norm (y-(a+b))-norm (b-a) := by
  simp only [dot_formula,norm,OrderedCircle.normSq,re_sub,im_sub,re_add,im_add]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem conj_sub' (a b : ComplexPair R) : conj (a-b)=conj a-conj b := by
  apply ext <;> simp only [re_conj,im_conj,re_sub,im_sub] <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem conjugated_sub (a b : ComplexPair R) (ha : norm a=1) (hb : norm b=1) :
    conj (a-b)=(b-a)*conj a*conj b := by
  have ha' : a*conj a=1 := by rw [mul_conj,ha]; rfl
  have hb' : b*conj b=1 := by rw [mul_conj,hb]; rfl
  rw [conj_sub']
  calc
    conj a-conj b = (b*conj b)*conj a-(a*conj a)*conj b := by rw [ha',hb']; grind
    _ = _ := by grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem norm_neg' (z : ComplexPair R) : norm (-z)=norm z := by
  unfold norm OrderedCircle.normSq
  change (-z.re)*(-z.re)+(-z.im)*(-z.im)=_
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem twice_on_first (a b v : ComplexPair R) (ha : norm a=1) (hv : norm v=1) :
    dot (twiceMeet a b v-(a+a)) (twiceMeet a b v-(b+b)) = 0 := by
  rw [circle_residual,show twiceMeet a b v-(a+b)= -((b-a)*v*conj a) by unfold twiceMeet; grind,
    norm_neg',norm_prod,norm_prod,norm_conj,ha,hv]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem twiceMeet_swap (a b v : ComplexPair R) (ha : norm a=1) :
    twiceMeet a b v = twiceMeet a v b := by
  have ha' : a*conj a=1 := by rw [mul_conj,ha]; rfl
  have h : ((b-a)*v-(v-a)*b)*conj a=b-v := by
    calc
      _ = (b-v)*(a*conj a) := by grind
      _ = _ := by rw [ha']; grind
  unfold twiceMeet
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem twice_on_second (a b v : ComplexPair R) (ha : norm a=1) (hb : norm b=1) :
    dot (twiceMeet a b v-(a+a)) (twiceMeet a b v-(v+v)) = 0 := by
  rw [twiceMeet_swap _ _ _ ha]
  exact twice_on_first a v b ha hb

theorem twiceMeet_ne_anchor (a b v : ComplexPair R) (ha : norm a=1)
    (hab : a≠b) (hav : a≠v) : twiceMeet a b v ≠ a+a := by
  intro e
  have e1 : (b-a)*(1-v*conj a)=0 := by unfold twiceMeet at e; grind
  have hba : b-a≠0 := by intro e; exact hab (by grind)
  have e2 := (no_zero_divisors _ _ e1).resolve_left hba
  have e3 : v*conj a=1 := by grind
  have hU : a*conj a=1 := by rw [mul_conj,ha]; rfl
  have hU' : conj a*a=1 := by rw [CommSemiring.mul_comm,hU]
  have hv : v=a := by
    calc
      v = v*(conj a*a) := by rw [hU']; grind
      _ = (v*conj a)*a := by grind
      _ = a := by rw [e3]; grind
  exact hav hv.symm

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem anchored_grids (a b v : ComplexPair R) :
    twiceMeet a b v-(a+b) = -((b-a)*v*conj a) ∧
    twiceMeet b a v-(a+b) = (b-a)*v*conj b := by
  unfold twiceMeet
  constructor <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem indexed_grids (P : Int → R × R) (n a b v : Int)
    (h0 : P 0=(1,0)) (hN : P (n+n)=(-1,0))
    (ha : ∀ j k, P (j+k)=OrderedCircle.cmul (P j) (P k))
    (hu : ∀ j, OrderedCircle.normSq (P j).1 (P j).2=1) :
    let z := SupportGeometry.circleZ P
    let A := z (2*a)
    let B := z (2*b)
    let V := z (2*v)
    twiceMeet A B V = A+B+(B-A)*z (n+2*(v-a)) ∧
    twiceMeet B A V = A+B+(B-A)*z (2*(v-b)) := by
  dsimp only
  let z := SupportGeometry.circleZ P
  let A := z (2*a)
  let B := z (2*b)
  let V := z (2*v)
  have ez (j : Int) : V*conj (z (2*j))=z (2*(v-j)) := by
    unfold V z
    rw [SupportGeometry.circleZ_conj P h0 ha hu,
      ← SupportGeometry.circleZ_add P ha,show 2*v+ -(2*j)=2*(v-j) by omega]
  have htr : z (n+2*(v-a))= -z (2*(v-a)) := by
    change SupportGeometry.circleZ P (n+2*(v-a)) = _
    rw [show n+2*(v-a)=2*(v-a)+n by omega]
    exact half_turn_circleZ P n _ hN ha
  have h1 := ez a
  have h2 := ez b
  change V*conj A=_ at h1
  change V*conj B=_ at h2
  obtain ⟨g1,g2⟩ := anchored_grids A B V
  change twiceMeet A B V=A+B+(B-A)*z (n+2*(v-a)) ∧
    twiceMeet B A V=A+B+(B-A)*z (2*(v-b))
  rw [htr,← h1,← h2]
  constructor <;> grind

end A359009.AnchorIntersections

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
