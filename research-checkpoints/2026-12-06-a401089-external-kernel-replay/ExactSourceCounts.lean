import SourceFormula

namespace A401089.ExactSourceCounts

open RationalCauchy ComplexPair SupportGeometry SupportFourier UnlabelledChords
open EvenPartition EvenCardinality OddCount PentagonCardinality SourceFormula

variable (P : Int → Completion × Completion) (n : Nat) (hn : 0 < n)
variable (h0 : P 0 = (1,0)) (hN : P (10*(n:Int)) = (-1,0))
variable (ha : ∀ a b, P (a+b) = OrderedCircle.cmul (P a) (P b))
variable (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2 = 1)
variable (hs : ∀ j, 0 < j → j < 10*(n:Int) → 0 < (P j).2)
variable (hx : ∀ j : Int, 0 < j → j < 20*(n:Int) → P j ≠ (1,0))
include hx

theorem source_odd (h : n % 2 = 1) :
    let w := unitPhase5 P n (by omega) h0 hN ha hu hs
    Counted (n * (3*n+1) / 2) (vertexSets P n w) := by
  rw [← odd_formula n h]
  exact a401089_at_phase P n hn h0 hN ha hu hs hx

theorem source_even_two_four (h : n % 6 = 2 ∨ n % 6 = 4) :
    let w := unitPhase5 P n (by omega) h0 hN ha hu hs
    Counted (4*n*n) (vertexSets P n w) := by
  rw [← residues_two_four n h]
  exact a401089_at_phase P n hn h0 hN ha hu hs hx

theorem source_even_six (h : n % 12 = 6) :
    let w := unitPhase5 P n (by omega) h0 hN ha hu hs
    Counted (4*n*n+25*n) (vertexSets P n w) := by
  rw [← residue_six n h]
  exact a401089_at_phase P n hn h0 hN ha hu hs hx

theorem source_even_zero (h : n % 12 = 0) :
    let w := unitPhase5 P n (by omega) h0 hN ha hu hs
    Counted (4*n*n+45*n) (vertexSets P n w) := by
  rw [← residue_zero n h]
  exact a401089_at_phase P n hn h0 hN ha hu hs hx

#print axioms source_odd
#print axioms source_even_two_four
#print axioms source_even_six
#print axioms source_even_zero
end A401089.ExactSourceCounts
