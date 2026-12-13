import ChordSeparation

namespace A359009.SharedAnchorArcBlock

open Lean.Grind Std A401089 ComplexPair SupportFourier SupportGeometry UnlabelledChords
open A359009.AnchorIntersections A359009.RadicalPower A359009.SharedAnchorSigns
open A359009.ChordSeparation

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem residual_left (a b : ComplexPair R) : residual a b (a+a)=0 := by
  simp only [residual,dot_formula,re_sub,im_sub]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem residual_swap (a b x : ComplexPair R) : residual a b x=residual b a x := dot_symm _ _

def TwoArcCuts (a b e f x y : ComplexPair R) : Prop :=
  ∃ p q, residual a b p=0 ∧ residual e f p=0 ∧ residual a b q=0 ∧ residual e f q=0 ∧
    side x y p*side x y q<0

theorem anchored_cuts_both (a b v x y : ComplexPair R) (ha : norm a=1) (hb : norm b=1)
    (hv : norm v=1) (hba : b≠a) (hbv : b≠v)
    (hx : residual a b x=0) (hy : residual a b y=0) (hxy : x≠y)
    (h : residual b v x*residual b v y<0) : TwoArcCuts a b b v x y := by
  let p := b+b
  let q := twiceMeet b a v
  have px : residual a b p=0 := by rw [residual_swap]; exact residual_left b a
  have py : residual b v p=0 := residual_left b v
  have qx : residual a b q=0 := by
    rw [residual_swap]
    exact twice_on_first b a v hb hv
  have qy : residual b v q=0 := twice_on_second b a v hb ha
  have hpq : p≠q := Ne.symm (twiceMeet_ne_anchor b a v hb hba hbv)
  exact ⟨p,q,px,py,qx,qy,separating_power_intersections a b b v p q x y
    px qx hx hy py qy hpq hxy h⟩

/-- For polygon circles with a shared diameter endpoint at index zero, at least
one of the two circles has a third diameter circle cutting both open sides
of the chord between the original crossings. -/
theorem shared_arc_block (P : Int → R × R) (n i j : Int)
    (h0 : P 0=(1,0)) (hN : P (n+n)=(-1,0))
    (ha : ∀ e f, P (e+f)=OrderedCircle.cmul (P e) (P f))
    (hu : ∀ e, OrderedCircle.normSq (P e).1 (P e).2=1)
    (hp : ∀ e, 0<e → e<2*n → 0<(P e).2)
    (hn : n%2=1) (hn3 : 3≤n) (hi0 : 0<i) (hib : i<n) (hj0 : 0<j) (hjb : j<n) (hij : i≠j) :
    let z := circleZ P
    let A := z 0
    let B := z (2*i)
    let C := z (2*j)
    let X := A+A
    let Y := twiceMeet A B C
    (∃ v : Int, 0<v ∧ v<n ∧ v≠i ∧ TwoArcCuts A B B (z (2*v)) X Y) ∨
    (∃ v : Int, 0<v ∧ v<n ∧ v≠j ∧ TwoArcCuts A C C (z (2*v)) X Y) := by
  let z := circleZ P
  let A := z 0
  let B := z (2*i)
  let C := z (2*j)
  let X := A+A
  let Y := twiceMeet A B C
  have UNIT (k : Int) : norm (z k)=1 := hu (k+k)
  have neq (k l : Int) (k0 : 0≤k) (kB : k<n) (l0 : 0≤l) (lB : l<n) (neq : k≠l) :
      z (2*k)≠z (2*l) := by
    intro H
    have hP : ∀ e, 0<e → e<n+n → 0<(P e).2 := fun e e0 eB=> hp e e0 (by omega)
    obtain ⟨m,hm⟩ := (circleZ_eq_iff_div P n _ _ (by omega) h0 hN ha hu hP).1 H
    have big (h : 1≤m) : 2*n≤2*n*m := by
      have E := Int.mul_le_mul_of_nonneg_left h (show 0≤2*n by omega)
      omega
    have small (h : m≤ -1) : 2*n*m≤ -2*n := by
      have E := Int.mul_le_mul_of_nonneg_left h (show 0≤2*n by omega)
      omega
    by_cases m0 : m=0
    · rw [m0,Int.mul_zero] at hm
      exact neq (by omega)
    · by_cases mb : 0<m
      · have E := big (by omega)
        omega
      · have E := small (by omega)
        omega
  have AB : A≠B := neq 0 i (by omega) (by omega) (by omega) hib (by omega)
  have AC : A≠C := neq 0 j (by omega) (by omega) (by omega) hjb (by omega)
  have Xne : X≠Y := Ne.symm (twiceMeet_ne_anchor A B C (UNIT 0) AB AC)
  rcases shared_anchor_witness P n i j h0 hN ha hu hp hn hn3 hi0 hib hj0 hjb hij with H|H
  · obtain ⟨v,v0,vb,vi,W⟩ := H
    exact .inl ⟨v,v0,vb,vi,anchored_cuts_both A B (z (2*v)) X Y (UNIT 0) (UNIT _) (UNIT _)
      (Ne.symm AB) (neq i v (by omega) hib (by omega) vb (Ne.symm vi))
      (residual_left A B) (twice_on_first A B C (UNIT 0) (UNIT _)) Xne W⟩
  · obtain ⟨v,v0,vb,vj,W⟩ := H
    exact .inr ⟨v,v0,vb,vj,anchored_cuts_both A C (z (2*v)) X Y (UNIT 0) (UNIT _) (UNIT _)
      (Ne.symm AC) (neq j v (by omega) hjb (by omega) vb (Ne.symm vj))
      (residual_left A C) (twice_on_second A B C (UNIT 0) (UNIT _)) Xne W⟩

end A359009.SharedAnchorArcBlock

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
