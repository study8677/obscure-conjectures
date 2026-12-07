import Init.Omega
namespace RankSixteenTriangleArithmetic

def chooseTwo (n : Nat) : Nat := n*(n-1)/2
def balanced (n s : Nat) : Nat :=
  let q := s/n
  let r := s%n
  (n-r)*chooseTwo q+r*chooseTwo (q+1)

theorem window (m e δ : Int) (hm : 67≤m) (he : e≤20)
    (hδ : 12≤δ) (hh : m=60-δ+e) : δ≤13 ∧ 19≤e ∧ δ-10≤3 := by omega
theorem wedges :
    ([19,20] : List Nat).all (fun e =>
      (List.range 3).all (fun s => 43+e < balanced 2 s+balanced 8 (2*e-s)) &&
      (List.range 6).all (fun s => 43+e < balanced 3 s+balanced 7 (2*e-s)) &&
      43+e < balanced 10 (2*e)+3*(23-e)) = true := by decide

#print axioms chooseTwo
#print axioms balanced
#print axioms window
#print axioms wedges
end RankSixteenTriangleArithmetic
