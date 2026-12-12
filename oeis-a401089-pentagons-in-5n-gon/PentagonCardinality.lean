import EvenCardinality

namespace A401089.PentagonCardinality
open RationalCauchy ComplexPair SupportGeometry SupportFourier UnlabelledChords
open EvenPartition EvenCardinality OddCount

/-- The four proposed branches in OEIS A401089, for positive n. -/
def conjectured (n : Nat) : Nat :=
  if n%2=1 then n*((3*n+1)/2) else evenNumber n

/-- At any ordered primitive phase parametrizing the regular outer polygon,
the count is an exact finite indexing of vertex sets, not labelled embeddings. -/
theorem a401089_at_phase (P : Int→Completion×Completion) (n : Nat) (hn : 0<n)
    (h0 : P 0=(1,0)) (hN : P (10*(n:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<10*(n:Int) → 0<(P j).2)
    (hx : ∀ j : Int, 0<j → j<20*(n:Int) → P j≠(1,0)) :
    let w := unitPhase5 P n (by omega) h0 hN ha hu hs
    Counted (conjectured n) (vertexSets P n w) := by
  by_cases hOdd : n%2=1
  · dsimp only
    unfold conjectured
    rw [ite_eq_left hOdd]
    exact odd_cardinality_at_phase P n hn hOdd h0 hN ha hu hs hx
  · let a := n/2
    have hA : 0<a := by omega
    have hNat : n=2*a := by omega
    have hInt : (n:Int)=2*(a:Int) := by omega
    have h10 : 10*(n:Int)=20*(a:Int) := by omega
    let S : Setup a := ⟨P,hA,h0,by rw [← h10]; exact hN,ha,hu,
      fun j hj hJ => hs j hj (by omega),fun j hj hJ => hx j hj (by omega)⟩
    have huW : ∀ (m : Int) (hm : 0<m) (hM : P (10*m)=(-1,0))
        (ht : ∀ j, 0<j → j<10*m → 0<(P j).2),
        (n:Int)=m →
          vertexSets P n (unitPhase5 P n (by omega) h0 hN ha hu hs)=
          vertexSets P m (unitPhase5 P m hm h0 hM ha hu ht) := by
      intro m hm hM ht E
      subst m
      rfl
    have hW := huW (2*(a:Int)) (by omega) (by rw [← hInt]; exact hN)
      (fun j h h' => hs j h (by omega)) hInt
    change _ = vertexSets S.phase (2*(a:Int)) S.w at hW
    simp only [conjectured,ite_eq_right hOdd]
    rw [hW,hNat]
    exact even_cardinality_at_phase S

/-- The ordered-circle construction supplies a phase at every positive order. -/
theorem a401089 (n : Nat) (hn : 0<n) :
    ∃ P : Int→Completion×Completion,
      ∃ (h0 : P 0=(1,0)) (hN : P (10*(n:Int))=(-1,0))
        (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
        (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
        (hs : ∀ j, 0<j → j<10*(n:Int) → 0<(P j).2),
      let w := unitPhase5 P n (by omega) h0 hN ha hu hs
      Counted (conjectured n) (vertexSets P n w) := by
  obtain ⟨P,h0,hN,ha,hu,hs,_,hx⟩ := CirclePolynomials.exists_primitive_ordered_phase (10*n) (by omega)
  rw [show ((10*n:Nat):Int)=10*(n:Int) by omega] at hN hs hx
  exact ⟨P,h0,hN,ha,hu,hs,a401089_at_phase P n hn h0 hN ha hu hs (fun j hj h => hx j hj (by omega))⟩

end A401089.PentagonCardinality
