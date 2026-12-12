import Lean

namespace A238822Even

abbrev Triple := Nat × Nat × Nat

def pairSums (r : Triple) : Triple :=
  ((r.1+r.2.1)/2, (r.2.1+r.2.2)/2, (r.2.2+r.1)/2)

def radii (s : Triple) : Triple :=
  (s.1+s.2.2-s.2.1, s.1+s.2.1-s.2.2, s.2.1+s.2.2-s.1)

def Bounds (n : Nat) (s : Triple) : Prop :=
  n ≤ s.1 ∧ s.1 ≤ 2*n ∧ n ≤ s.2.1 ∧ s.2.1 ≤ 2*n ∧
  n ≤ s.2.2 ∧ s.2.2 ≤ 2*n

def PairBounds (n : Nat) (r : Triple) : Prop :=
  2*n ≤ r.1+r.2.1 ∧ r.1+r.2.1 ≤ 4*n ∧
  2*n ≤ r.2.1+r.2.2 ∧ r.2.1+r.2.2 ≤ 4*n ∧
  2*n ≤ r.2.2+r.1 ∧ r.2.2+r.1 ≤ 4*n

def SameParity (r : Triple) : Prop :=
  r.1%2=r.2.1%2 ∧ r.2.1%2=r.2.2%2

def Proper (n : Nat) (r : Triple) : Prop :=
  0<r.1 ∧ r.1<3*n ∧ 0<r.2.1 ∧ r.2.1<3*n ∧ 0<r.2.2 ∧ r.2.2<3*n

def Corner (n : Nat) (s : Triple) : Prop :=
  s=(n,2*n,n) ∨ s=(n,n,2*n) ∨ s=(2*n,n,n) ∨
  s=(2*n,n,2*n) ∨ s=(2*n,2*n,n) ∨ s=(n,2*n,2*n)

theorem preimage_box {n : Nat} {s : Triple} (hs : Bounds n s) :
    PairBounds n (radii s) ∧ SameParity (radii s) ∧ pairSums (radii s)=s := by
  rcases s with ⟨a,b,c⟩
  simp only [Bounds,PairBounds,SameParity,radii,pairSums,Prod.mk.injEq] at *
  rcases hs with ⟨_,_,_,_,_,_⟩
  omega

theorem image_box {n : Nat} {r : Triple} (hp : PairBounds n r) (hm : SameParity r) :
    Bounds n (pairSums r) ∧ radii (pairSums r)=r := by
  rcases r with ⟨a,b,c⟩
  simp only [PairBounds,SameParity,Bounds,radii,pairSums,Prod.mk.injEq] at *
  rcases hp with ⟨_,_,_,_,_,_⟩
  rcases hm with ⟨_,_⟩
  omega

private theorem extreme {n x y z : Nat}
    (hx : n≤x) (hx' : x≤2*n) (hy : n≤y) (hy' : y≤2*n) (hz : n≤z) (hz' : z≤2*n)
    (bad : ¬ (0<x+y-z ∧ x+y-z<3*n)) :
    (x=n ∧ y=n ∧ z=2*n) ∨ (x=2*n ∧ y=2*n ∧ z=n) := by
  by_cases k : x+y-z=0
  · left
    omega
  · right
    omega

theorem improper_iff_corner {n : Nat} {s : Triple} (hs : Bounds n s) :
    ¬Proper n (radii s) ↔ Corner n s := by
  rcases s with ⟨a,b,c⟩
  change (n≤a ∧ a≤2*n ∧ n≤b ∧ b≤2*n ∧ n≤c ∧ c≤2*n) at hs
  rcases hs with ⟨a0,a1,b0,b1,c0,c1⟩
  change (¬ (0<a+c-b ∧ a+c-b<3*n ∧ 0<a+b-c ∧ a+b-c<3*n ∧
    0<b+c-a ∧ b+c-a<3*n)) ↔ Corner n (a,b,c)
  constructor
  · intro h
    by_cases u : 0<a+c-b ∧ a+c-b<3*n
    · by_cases v : 0<a+b-c ∧ a+b-c<3*n
      · have w : ¬ (0<b+c-a ∧ b+c-a<3*n) := fun ⟨w0,w1⟩ =>
          h ⟨u.1,u.2,v.1,v.2,w0,w1⟩
        rcases extreme b0 b1 c0 c1 a0 a1 w with ⟨eb,ec,ea⟩|⟨eb,ec,ea⟩
        · exact Or.inr (Or.inr (Or.inl (Prod.ext ea (Prod.ext eb ec))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Prod.ext ea (Prod.ext eb ec))))))
      · rcases extreme a0 a1 b0 b1 c0 c1 v with ⟨ea,eb,ec⟩|⟨ea,eb,ec⟩
        · exact Or.inr (Or.inl (Prod.ext ea (Prod.ext eb ec)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext ea (Prod.ext eb ec))))))
    · rcases extreme a0 a1 c0 c1 b0 b1 u with ⟨ea,ec,eb⟩|⟨ea,ec,eb⟩
      · exact Or.inl (Prod.ext ea (Prod.ext eb ec))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Prod.ext ea (Prod.ext eb ec)))))
  · intro h ok
    unfold Corner at h
    rcases h with E|E|E|E|E|E <;>
      simp only [Prod.mk.injEq] at E <;> rcases E with ⟨ea,eb,ec⟩ <;>
      rcases ok with ⟨_,_,_,_,_,_⟩ <;> omega

theorem pair_bounds_control_difference {n : Nat} {r : Triple} (h : PairBounds n r) :
    r.1 ≤ r.2.1+2*n ∧ r.2.1 ≤ r.1+2*n ∧
    r.2.1 ≤ r.2.2+2*n ∧ r.2.2 ≤ r.2.1+2*n ∧
    r.2.2 ≤ r.1+2*n ∧ r.1 ≤ r.2.2+2*n := by
  rcases r with ⟨a,b,c⟩
  simp only [PairBounds] at h
  rcases h with ⟨_,_,_,_,_,_⟩
  dsimp
  omega

end A238822Even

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
