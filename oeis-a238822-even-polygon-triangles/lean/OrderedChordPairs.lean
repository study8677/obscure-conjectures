import Lean
import OrderedCircle
import SupportGeometry

/-! Chord crossing in the regular-triangle direction system, specialized from
the published ordered-circle closed-segment theorem (A401089). -/
namespace A238822Even.OrderedChordPairs

open Lean.Grind Std A401089 OrderedCircle SupportGeometry ComplexPair
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def meet (P : Int → R × R) (n r s : Int) : Prop :=
  let z (k : Int) := P (k+k)
  let a := z (2*n-s)
  let b := z (2*n+s)
  let c := z r
  ∃ u v : R, 0≤u ∧ u≤1 ∧ 0≤v ∧ v≤1 ∧
    mix u a.1 b.1=mix v c.1 c.1 ∧ mix u a.2 b.2=mix v (-c.2) c.2

theorem meet_exact (P : Int → R × R) (n r s : Int) (n0 : 0<n)
    (h0 : P 0=(1,0)) (hN : P (6*n)=(-1,0))
    (hadd : ∀ a b, P (a+b)=cmul (P a) (P b))
    (hunit : ∀ a, normSq (P a).1 (P a).2=1)
    (hpos : ∀ k, 0<k → k<6*n → 0<(P k).2)
    (r0 : 0<r) (r3 : r<3*n) (s0 : 0<s) (s3 : s<3*n) :
    meet P n r s ↔ r-s≤2*n ∧ s-r≤2*n ∧ 2*n≤r+s ∧ r+s≤4*n := by
  have H := adjacent_chords P (6*n) (2*n) r s h0 hN hadd hunit hpos
    (by omega) r0 s0 (by omega) (by omega) (by omega)
  unfold meet
  exact H.trans (by omega)

theorem all_three_meet_by_sums (P : Int → R × R) (n r s t : Int) (n0 : 0<n)
    (h0 : P 0=(1,0)) (hN : P (6*n)=(-1,0))
    (hadd : ∀ a b, P (a+b)=cmul (P a) (P b))
    (hunit : ∀ a, normSq (P a).1 (P a).2=1)
    (hpos : ∀ k, 0<k → k<6*n → 0<(P k).2)
    (r0 : 0<r) (r3 : r<3*n) (s0 : 0<s) (s3 : s<3*n)
    (t0 : 0<t) (t3 : t<3*n) :
    meet P n r s ∧ meet P n s t ∧ meet P n t r ↔
      2*n≤r+s ∧ r+s≤4*n ∧ 2*n≤s+t ∧ s+t≤4*n ∧ 2*n≤t+r ∧ t+r≤4*n := by
  rw [meet_exact P n r s n0 h0 hN hadd hunit hpos r0 r3 s0 s3,
      meet_exact P n s t n0 h0 hN hadd hunit hpos s0 s3 t0 t3,
      meet_exact P n t r n0 h0 hN hadd hunit hpos t0 t3 r0 r3]
  constructor
  · rintro ⟨⟨_,_,a,b⟩,⟨_,_,c,d⟩,⟨_,_,e,f⟩⟩
    exact ⟨a,b,c,d,e,f⟩
  · rintro ⟨a,b,c,d,e,f⟩
    exact ⟨⟨by omega,by omega,a,b⟩,⟨by omega,by omega,c,d⟩,
      ⟨by omega,by omega,e,f⟩⟩

theorem closed_segment_meet (P : Int → R × R) (n anchor r s : Int) (n0 : 0<n)
    (h0 : P 0=(1,0)) (hN : P (6*n)=(-1,0))
    (hadd : ∀ a b, P (a+b)=cmul (P a) (P b))
    (hunit : ∀ a, normSq (P a).1 (P a).2=1)
    (hpos : ∀ k, 0<k → k<6*n → 0<(P k).2)
    (r0 : 0<r) (r3 : r<3*n) (s0 : 0<s) (s3 : s<3*n) :
    meets (circleZ P (anchor-r)) (circleZ P (anchor+r))
      (circleZ P (anchor+2*n-s)) (circleZ P (anchor+2*n+s)) ↔
        meet P n r s := by
  have h := cyclic_chords_meet P (6*n) anchor (2*n) r s h0 hN hadd hunit hpos
    (by omega) r0 s0 (by omega) (by omega) (by omega)
  rw [show 6*n-2*n=4*n by omega] at h
  exact h.trans (meet_exact P n r s n0 h0 hN hadd hunit hpos r0 r3 s0 s3).symm

omit [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem endpoints_integral (t r : Int) (h : t%2=r%2) :
    ∃ a b : Int, t-r=2*a ∧ t+r=2*b ∧ b-a=r := by
  refine ⟨(t-r)/2,(t+r)/2,?_,?_,?_⟩ <;> omega

end A238822Even.OrderedChordPairs

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
