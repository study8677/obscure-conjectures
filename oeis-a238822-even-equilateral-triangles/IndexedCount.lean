import EvenChordGeometry

namespace EquilateralChord.IndexedCount
open Lean.Grind Std A401089 ComplexPair SupportGeometry SupportFourier
open CountConcurrent EvenChordGeometry
attribute [local instance] Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

abbrev Indexed := Nat × Triple

def indexedOf (k : Nat) (p : Triple) : List Indexed :=
  (List.range k).map (fun i=>(2*i+((p.1+3*(k:Int))%2).toNat,p))

theorem indexedOf_mem (k s : Nat) (p q : Triple) :
    (s,q)∈indexedOf k p ↔
      p=q ∧ s<2*k ∧ (s:Int)%2=(p.1+3*(k:Int))%2 := by
  simp only [indexedOf,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,e,rfl⟩
    exact ⟨rfl,by omega,by omega⟩
  · rintro ⟨rfl,h,r⟩
    exact ⟨s/2,by omega,by omega,rfl⟩

theorem indexedOf_nodup (k : Nat) (p : Triple) : (indexedOf k p).Nodup := by
  rw [indexedOf,List.Nodup,List.pairwise_map]
  exact List.nodup_range.imp (fun h e=>h (by have l := congrArg Prod.fst e; simp only at l; omega))

def indexedChords (w : ComplexPair R) (k : Nat) : List Indexed :=
  (surviving w k).flatMap (indexedOf k)

omit [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem surviving_nodup (w : ComplexPair R) (k : Nat) : (surviving w k).Nodup :=
  List.Pairwise.filter _ (eligibleTriples_nodup k)

omit [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem indexedChords_nodup (w : ComplexPair R) (k : Nat) : (indexedChords w k).Nodup := by
  rw [indexedChords,List.Nodup,List.pairwise_flatMap]
  exact ⟨fun p _=>indexedOf_nodup k p,(surviving_nodup w k).imp (fun ne a ha b hb e=>by
    subst b
    rcases a with ⟨s,q⟩
    have X := (indexedOf_mem k s _ q).mp ha
    have Y := (indexedOf_mem k s _ q).mp hb
    exact ne (X.1.trans Y.1.symm))⟩

theorem indexed_flat_length (k : Nat) (L : List Triple) :
    (L.flatMap (indexedOf k)).length=k*L.length := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons,indexedOf,ih,Nat.mul_succ,Nat.add_comm]

theorem indexedChords_length (w : ComplexPair R) (k : Nat) (hk : 0<k)
    (root : A401089.RootCharacterSum.IsExactRoot w (12*k))
    (hInt : ∀ c : Int,c≠0→(c:ComplexPair R)≠0) :
    (indexedChords w k).length=k*((2*k+1)^3-(18*k-5+(if k%5=0 then 12 else 0))) := by
  rw [indexedChords,indexed_flat_length,surviving_length w k hk root hInt ComplexPair.no_zero_divisors]

theorem indexedChords_exact (P : Int → R × R) (k s : Nat) (x y z : Int) (hk : 0<k)
    (h0 : P 0=(1,0)) (hN : P (12*(k:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<12*(k:Int) → 0<(P j).2)
    (hInt : ∀ c : Int,c≠0→(c:ComplexPair R)≠0)
    (hx : -3*(k:Int)<x ∧ x<3*(k:Int)) (hy : -3*(k:Int)<y ∧ y<3*(k:Int))
    (hz : -3*(k:Int)<z ∧ z<3*(k:Int)) :
    (s,x,y,z)∈indexedChords (circleZ P 1) k ↔
      s<2*k ∧ (s:Int)%2=(x+3*(k:Int))%2 ∧ SameParity (x,y,z) ∧
      chordMeets P k s x ((s:Int)+4*k) y ∧
      chordMeets P k ((s:Int)+4*k) y ((s:Int)+8*k) z ∧
      chordMeets P k ((s:Int)+8*k) z s x ∧
      ¬(∃ p : ComplexPair R,
        dot p (circleZ P s)=(circleZ P (x+3*k)).re ∧
        dot p (circleZ P ((s:Int)+4*k))=(circleZ P (y+3*k)).re ∧
        dot p (circleZ P ((s:Int)+8*k))=(circleZ P (z+3*k)).re) := by
  have root := circle_root P k hk h0 hN ha hs
  have G := geometric_eligible P k s (x,y,z) h0 hN ha hu hs (by omega) hx hy hz
  have C := geometric_concurrent P k s x y z hk h0 hN ha hu hs
  simp only [indexedChords,List.mem_flatMap,indexedOf_mem]
  constructor
  · rintro ⟨p,M,rfl,S,Parity⟩
    obtain ⟨V,W⟩ := (surviving_exact (circleZ P 1) k hk root hInt ComplexPair.no_zero_divisors _).mp M
    obtain ⟨par,AB,BC,CA⟩ := G.mp V
    exact ⟨S,Parity,par,AB,BC,CA,fun c=>W ((C V).mpr c)⟩
  · rintro ⟨S,Parity,par,AB,BC,CA,n⟩
    have V := G.mpr ⟨par,AB,BC,CA⟩
    exact ⟨(x,y,z),(surviving_exact (circleZ P 1) k hk root hInt ComplexPair.no_zero_divisors _).mpr
      ⟨V,fun w=>n ((C V).mp w)⟩,rfl,S,Parity⟩

end EquilateralChord.IndexedCount
