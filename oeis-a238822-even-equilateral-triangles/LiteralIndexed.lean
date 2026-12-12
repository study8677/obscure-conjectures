import TriangleRealization

namespace EquilateralChord.LiteralIndexed
open Lean.Grind Std A401089 LiteralGeometry CanonicalLabels TriangleRealization ComplexPair SupportFourier SupportGeometry UnlabelledChords
open EvenChordGeometry EquilateralIntersections NormalizeTriangle IndexedCount
attribute [local instance] Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {k : Nat} (F : FinePhase R k)

theorem placed_iff_indexed (s : Nat) (x y z : Int)
    (hInt : ∀ c : Int,c≠0→(c:ComplexPair R)≠0)
    (hx : -3*(k:Int)<x ∧ x<3*(k:Int)) (hy : -3*(k:Int)<y ∧ y<3*(k:Int))
    (hz : -3*(k:Int)<z ∧ z<3*(k:Int)) :
    (s,x,y,z)∈indexedChords (F.Z 1) k ↔
    s<2*k ∧ (s:Int)%2=(x+3*(k:Int))%2 ∧ SameParity (x,y,z) ∧
      ∃ a b c, Placed F s x y z a b c ∧ F.Literal a b c := by
  have hh := indexedChords_exact F.P k s x y z F.posK F.zero F.half F.add F.unit F.pos hInt hx hy hz
  have G := geometric_eligible F.P k s (x,y,z) F.zero F.half F.add F.unit F.pos
    (by have h := F.posK; omega) hx hy hz
  have CC (v : ValidOffsets k (x,y,z)) := geometric_concurrent F.P k s x y z F.posK F.zero F.half F.add F.unit F.pos v
  have S (v : ValidOffsets k (x,y,z)) := root_support_iff F.P k x y z F.zero F.half F.add F.unit v
  constructor
  · intro i
    obtain ⟨sk,px,par,AB,BC,CA,nc⟩ := hh.mp i
    have v := G.mpr ⟨par,AB,BC,CA⟩
    have n := fun h=>nc ((CC v).mp ((S v).mpr h))
    obtain ⟨b,B0,B1⟩ := AB
    obtain ⟨c,C1,C2⟩ := BC
    obtain ⟨a,A2,A0⟩ := CA
    have pl : Placed F s x y z a b c := ⟨A0,B0,B1,C1,C2,A2⟩
    exact ⟨sk,px,par,a,b,c,pl,placed_literal F s x y z a b c pl v px n⟩
  · rintro ⟨sk,px,par,a,b,c,P,L⟩
    have AB : chordMeets F.P k s x ((s:Int)+4*k) y := ⟨b,P.2.1,P.2.2.1⟩
    have BC : chordMeets F.P k ((s:Int)+4*k) y ((s:Int)+8*k) z := ⟨c,P.2.2.2.1,P.2.2.2.2.1⟩
    have CA : chordMeets F.P k ((s:Int)+8*k) z s x := ⟨a,P.2.2.2.2.2,P.1⟩
    have v := G.mpr ⟨par,AB,BC,CA⟩
    have n := placed_ne_sum F s x y z a b c P L.1
    exact hh.mpr ⟨sk,px,par,AB,BC,CA,fun h=>n ((S v).mp ((CC v).mpr h))⟩

theorem indexed_witness (p : Indexed) (hInt : ∀ c : Int,c≠0→(c:ComplexPair R)≠0)
    (h : p∈indexedChords (F.Z 1) k) :
    ∃ a b c, Placed F p.1 p.2.1 p.2.2.1 p.2.2.2 a b c ∧ F.Literal a b c := by
  rcases p with ⟨s,x,y,z⟩
  have m := List.mem_flatMap.mp h
  obtain ⟨q,hq,H⟩ := m
  have eq := (indexedOf_mem k s q (x,y,z)).mp H
  obtain ⟨rfl,_,_⟩ := eq
  have root := circle_root F.P k F.posK F.zero F.half F.add F.pos
  have v := ((CountConcurrent.surviving_exact (F.Z 1) k F.posK root hInt ComplexPair.no_zero_divisors _).mp hq).1
  simp only [ValidOffsets] at v
  exact ((placed_iff_indexed F s x y z hInt (by omega) (by omega) (by omega)).mp h).2.2.2

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem norm_neg (a : ComplexPair R) : norm (-a)=norm a := by
  have e : (-a).re= -a.re := rfl
  have f : (-a).im= -a.im := rfl
  simp only [norm,OrderedCircle.normSq,e,f]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem norm_diff_symm (a b : ComplexPair R) : norm (a-b)=norm (b-a) := by
  rw [show a-b= -(b-a) by grind,norm_neg]

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem raw_edge_symm (a b : ComplexPair R) : F.RawEdge a b ↔ F.RawEdge b a := by
  simp only [FinePhase.RawEdge]
  grind

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem literal_cycles (a b c A B C : ComplexPair R)
    (h : F.Literal a b c) (p : (A,B,C)∈cycles a b c) : F.Literal A B C := by
  have hAB := raw_edge_symm F a b
  have hBC := raw_edge_symm F b c
  have hCA := raw_edge_symm F c a
  have nAB := norm_diff_symm a b
  have nBC := norm_diff_symm b c
  have nCA := norm_diff_symm c a
  simp only [cycles,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at p
  rcases p with (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;>
    simp only [FinePhase.Literal] at * <;> grind

theorem literal_witness (a b c : ComplexPair R) (h : F.Literal a b c)
    (hInt : ∀ c : Int,c≠0→(c:ComplexPair R)≠0) :
    ∃ s x y z A B C, (s,x,y,z)∈indexedChords (F.Z 1) k ∧ (A,B,C)∈cycles a b c ∧
      Placed F s x y z A B C ∧ F.Literal A B C := by
  obtain ⟨s,A,B,C,sk,p,ab,bc,ca⟩ := literal_canonical F a b c h
  obtain ⟨e,ep,eb,eq,eA,eB⟩ := ab
  obtain ⟨f,fp,fb,fq,fB,fC⟩ := bc
  obtain ⟨g,gp,gb,gq,gC,gA⟩ := ca
  let x := e-3*(k:Int)
  let y := f-3*(k:Int)
  let z := g-3*(k:Int)
  have X : x+3*(k:Int)=e := by dsimp [x]; omega
  have Y : y+3*(k:Int)=f := by dsimp [y]; omega
  have Z : z+3*(k:Int)=g := by dsimp [z]; omega
  have K := F.posK
  have T : Placed F s x y z A B C := by
    unfold Placed
    rw [X,Y,Z]
    exact ⟨eA,eB,fB,fC,gC,gA⟩
  have L := literal_cycles F a b c A B C h p
  have i := (placed_iff_indexed F s x y z hInt
    (by dsimp [x]; omega) (by dsimp [y]; omega) (by dsimp [z]; omega)).mpr
    ⟨sk,by rwa [X],by simp only [SameParity,x,y,z]; omega,A,B,C,T,L⟩
  exact ⟨s,x,y,z,A,B,C,i,p,T,L⟩

end EquilateralChord.LiteralIndexed
