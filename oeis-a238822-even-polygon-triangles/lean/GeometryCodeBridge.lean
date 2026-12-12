import TriangleGeometry
import TriangleCodes
import PhasePolynomial

namespace A238822.GeometryCodeBridge

open Lean.Grind Std A401089 A401089.ComplexPair A401089.UnlabelledChords
open A401089.RationalCauchy A401089.RootCharacterSum A401089.PolynomialFrobenius
open A238822.TriangleGeometry A238822Even
attribute [local instance] Ring.intCast Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n : Nat}

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem phaseZero (P : Phase R (n:Int)) :
    phaseZ P 0=1 := by
  unfold phaseZ A401089.SupportGeometry.circleZ
  rw [show (0:Int)+0=0 by omega,P.zero]
  rfl

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem phase_nat_pow (P : Phase R (n:Int)) (j : Nat) :
    (phaseZ P 1)^j=phaseZ P (j:Int) := by
  induction j with
  | zero => exact (phaseZero P).symm
  | succ j ih => rw [Semiring.pow_succ,ih,Int.natCast_succ,phaseZ_add]

theorem phase_exact (P : Phase R (n:Int)) (_hn : 0<n) :
    IsExactRoot (phaseZ P 1) (6*n) := by
  refine ⟨?_,?_⟩
  · rw [phase_nat_pow,show ((6*n:Nat):Int)=0+6*(n:Int) by omega,
      phaseZ_period,phaseZero]
  · intro j hj hjB
    rw [phase_nat_pow]
    have hM : P.point (3*(n:Int)+(3*(n:Int)))=(-1,0) := by
      rw [show 3*(n:Int)+(3*(n:Int))=6*(n:Int) by omega]; exact P.antipode
    change A401089.SupportGeometry.circleZ P.point (j:Int) ≠ 1
    exact circleZ_nontrivial P.point (3*(n:Int)) (j:Int) hM P.add
      (fun i i0 iB => P.positive i i0 (by omega)) (by omega) (by omega)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem real_pair (x : ComplexPair R) : x+conj x=real (x.re+x.re) := by
  apply ext <;> simp only [re_add,im_add,re_conj,im_conj,re_real,im_real] <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem re_zero (x : R) : real x=0 ↔ x=0 := by
  constructor
  · intro e
    exact congrArg ComplexPair.re e
  · rintro rfl; rfl

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem radius_pair (P : Phase R (n:Int)) (j : Nat) (hj : j≤6*n) :
    (phaseZ P 1)^j + (phaseZ P 1)^(6*n-j) =
      real ((phaseZ P (j:Int)).re+(phaseZ P (j:Int)).re) := by
  rw [phase_nat_pow,phase_nat_pow,show ((6*n-j:Nat):Int)= -(j:Int)+6*(n:Int) by omega,
    phaseZ_period,← phaseZ_conj,real_pair]

theorem sum_criterion (P : Phase R (n:Int)) (a b c : Nat) (ha : a≤6*n) (hb : b≤6*n)
    (hc : c≤6*n) :
    sumR (ResidueLift.signed (6*n) a b c) (fun j => (phaseZ P 1)^j) ≠ 0 ↔
      (phaseZ P (a:Int)).re+(phaseZ P (b:Int)).re+(phaseZ P (c:Int)).re ≠ 0 := by
  let z := phaseZ P 1
  have eq : sumR (ResidueLift.signed (6*n) a b c) (fun j => z^j) =
      (z^a+z^(6*n-a))+(z^b+z^(6*n-b))+(z^c+z^(6*n-c)) := by
    unfold ResidueLift.signed
    simp only [sumR]
    grind
  rw [eq,radius_pair P a ha,radius_pair P b hb,radius_pair P c hc,
    ← real_add,← real_add]
  simp only [ne_eq,re_zero]
  grind

theorem concrete_phase (n : Nat) (hn : 0<n) : Nonempty (Phase Completion (n:Int)) := by
  obtain ⟨P,h0,hN,ha,hu,hs⟩ := CirclePolynomials.ordered_phase_exists (6*n) (by omega)
  exact ⟨⟨P,h0,by rw [show (6:Int)*(n:Int)=((6*n:Nat):Int) by omega]; exact hN,ha,hu,
    fun i i0 iB => hs i i0 (by omega)⟩⟩

def RealizedCode {n : Nat} (P : Phase R (n:Int)) (i : Nat) (r : Triple) : Prop :=
  i<n ∧ i%2=r.1%2 ∧ SameParity r ∧ Proper n r ∧
    ∃ a c d : ComplexPair R,
      ChordTriangle P (i:Int) (r.1:Int) (r.2.1:Int) (r.2.2:Int) a c d

theorem code_geometric {k i : Nat} {r : Triple} (hk : 0<k) (P : Phase R ((2*k:Nat):Int))
    (hInt : ∀ j : Int, j≠0 → (j:R)≠0) :
    (i,r)∈orientedCatalogue k ↔ RealizedCode P i r := by
  have hn : 0<2*k := by omega
  rw [code_spec hk _ (phase_exact P hn) (intCast_nonzero hInt) no_zero_divisors]
  rcases r with ⟨r,s,t⟩
  change (i<2*k ∧ i%2=r%2 ∧ Proper (2*k) (r,s,t) ∧ PairBounds (2*k) (r,s,t) ∧
    SameParity (r,s,t) ∧ sumR (ResidueLift.signed (6*(2*k)) r s t) (fun j => (phaseZ P 1)^j)≠0)
    ↔ RealizedCode P i (r,s,t)
  have bridge (pr : Proper (2*k) (r,s,t)) :=
    chordTriangle_exists_iff P (by omega) (i:Int) (r:Int) (s:Int) (t:Int)
      (by unfold Proper at pr; dsimp at pr; omega) (by unfold Proper at pr; dsimp at pr; omega)
      (by unfold Proper at pr; dsimp at pr; omega) (by unfold Proper at pr; dsimp at pr; omega)
      (by unfold Proper at pr; dsimp at pr; omega) (by unfold Proper at pr; dsimp at pr; omega)
  have nz (pr : Proper (2*k) (r,s,t)) :=
    sum_criterion P r s t (by unfold Proper at pr; dsimp at pr; omega)
      (by unfold Proper at pr; dsimp at pr; omega) (by unfold Proper at pr; dsimp at pr; omega)
  constructor
  · rintro ⟨ib,hp,pr,pb,sp,z⟩
    refine ⟨ib,hp,sp,pr,(bridge pr).2 ⟨?_,(nz pr).mp z⟩⟩
    unfold PairBounds at pb
    dsimp at pb
    omega
  · rintro ⟨ib,hp,sp,pr,g⟩
    obtain ⟨pb,z⟩ := (bridge pr).1 g
    refine ⟨ib,hp,pr,?_,sp,(nz pr).mpr z⟩
    unfold PairBounds
    dsimp
    omega

theorem code_geometric_concrete {k i : Nat} {r : Triple} (hk : 0<k)
    (P : Phase Completion ((2*k:Nat):Int)) :
    (i,r)∈orientedCatalogue k ↔ RealizedCode P i r :=
  code_geometric hk P PhasePolynomial.completion_int_nonzero

end A238822.GeometryCodeBridge
