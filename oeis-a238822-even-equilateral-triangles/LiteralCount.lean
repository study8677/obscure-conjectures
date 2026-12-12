import PlacedUniqueness

namespace EquilateralChord.LiteralCount
open Lean.Grind Std A401089 LiteralGeometry CanonicalLabels TriangleRealization LiteralIndexed PlacedUniqueness ComplexPair
open EvenChordGeometry IndexedCount CountConcurrent
attribute [local instance] Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {k : Nat} (F : FinePhase R k)
abbrev Points (R : Type) := ComplexPair R × ComplexPair R × ComplexPair R
abbrev VertexSet (R : Type) := ComplexPair R→Prop

def vertices (p : Points R) : VertexSet R :=
  fun x=>x=p.1 ∨ x=p.2.1 ∨ x=p.2.2

omit [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem cycles_same_set (p q : Points R) (h : q∈cycles p.1 p.2.1 p.2.2) : vertices p=vertices q := by
  rcases p with ⟨a,b,c⟩
  simp only [cycles,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> funext x <;> simp only [vertices] <;> grind

omit [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem set_same_cycles (a b c A B C : ComplexPair R)
    (AB : A≠B) (BC : B≠C) (CA : C≠A)
    (h : vertices (a,b,c)=vertices (A,B,C)) : (A,B,C)∈cycles a b c := by
  have ma : vertices (a,b,c) A := h ▸ Or.inl rfl
  have mb : vertices (a,b,c) B := h ▸ Or.inr (Or.inl rfl)
  have mc : vertices (a,b,c) C := h ▸ Or.inr (Or.inr rfl)
  simp only [vertices] at ma mb mc
  simp only [cycles,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  grind

def Represents (p : Indexed) (v : Points R) : Prop :=
  Placed F p.1 p.2.1 p.2.2.1 p.2.2.2 v.1 v.2.1 v.2.2 ∧ F.Literal v.1 v.2.1 v.2.2

theorem indexed_property (p : Indexed) (hInt : ∀ c : Int,c≠0→(c:ComplexPair R)≠0)
    (h : p∈indexedChords (F.Z 1) k) : p.1<2*k ∧ ValidOffsets k p.2 := by
  rcases p with ⟨s,x,y,z⟩
  obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨rfl,hs,_⟩ := (indexedOf_mem k s q (x,y,z)).mp hm
  have r := circle_root F.P k F.posK F.zero F.half F.add F.pos
  exact ⟨hs,((surviving_exact (F.Z 1) k F.posK r hInt no_zero_divisors _).mp hq).1⟩

theorem exists_rep (p : Indexed) (hInt : ∀ c : Int,c≠0→(c:ComplexPair R)≠0)
    (h : p∈indexedChords (F.Z 1) k) : ∃ v, Represents F p v := by
  obtain ⟨a,b,c,m,n⟩ := indexed_witness F p hInt h
  exact ⟨(a,b,c),m,n⟩

noncomputable def chooseRep (hInt : ∀ c : Int,c≠0→(c:ComplexPair R)≠0) (p : Indexed) : Points R :=
  if h : p∈indexedChords (F.Z 1) k then Classical.choose (exists_rep F p hInt h) else (0,0,0)

theorem choose_rep (hInt : ∀ c : Int,c≠0→(c:ComplexPair R)≠0) (p : Indexed)
    (h : p∈indexedChords (F.Z 1) k) : Represents F p (chooseRep F hInt p) := by
  rw [chooseRep,dite_eq_left h]
  exact Classical.choose_spec (exists_rep F p hInt h)

theorem chosen_unique (p : Indexed) (v w : Points R)
    (h : Represents F p v) (j : Represents F p w) : v=w := by
  rcases p with ⟨s,x,y,z⟩
  rcases v with ⟨a,b,c⟩
  rcases w with ⟨A,B,C⟩
  exact placed_unique_points F s x y z a b c A B C h.1 j.1

theorem chosen_sets_injective (hInt : ∀ c : Int,c≠0→(c:ComplexPair R)≠0)
    (p q : Indexed) (hp : p∈indexedChords (F.Z 1) k) (hq : q∈indexedChords (F.Z 1) k)
    (e : vertices (chooseRep F hInt p)=vertices (chooseRep F hInt q)) : p=q := by
  have P := choose_rep F hInt p hp
  have Q := choose_rep F hInt q hq
  have hp' := indexed_property F p hInt hp
  have hq' := indexed_property F q hInt hq
  rcases p with ⟨s,x,y,z⟩
  rcases q with ⟨t,X,Y,Z⟩
  generalize chooseRep F hInt (s,x,y,z)=pOut at P e
  generalize chooseRep F hInt (t,X,Y,Z)=qOut at Q e
  rcases pOut with ⟨a,b,c⟩
  rcases qOut with ⟨A,B,C⟩
  have Cy := set_same_cycles a b c A B C Q.2.1 Q.2.2.1 Q.2.2.2.1 e
  exact placed_unique_index F s t x y z X Y Z a b c A B C hp'.1 hq'.1 hp'.2 hq'.2
    P.2.1 P.2.2.1 P.2.2.2.1 P.1 Q.1 Cy

def IsTriangleSet (S : VertexSet R) : Prop :=
  ∃ a b c, F.Literal a b c ∧ S=vertices (a,b,c)

noncomputable def triangleSets (hInt : ∀ c : Int,c≠0→(c:ComplexPair R)≠0) : List (VertexSet R) :=
  (indexedChords (F.Z 1) k).map (fun p=>vertices (chooseRep F hInt p))

theorem triangleSets_exact (hInt : ∀ c : Int,c≠0→(c:ComplexPair R)≠0) (S : VertexSet R) :
    S∈triangleSets F hInt ↔ IsTriangleSet F S := by
  rw [triangleSets,List.mem_map]
  constructor
  · rintro ⟨p,hp,rfl⟩
    have e := (choose_rep F hInt p hp).2
    exact ⟨_,_,_,e,rfl⟩
  · rintro ⟨a,b,c,h,rfl⟩
    obtain ⟨s,x,y,z,A,B,C,idx,cy,P,L⟩ := literal_witness F a b c h hInt
    refine ⟨(s,x,y,z),idx,?_⟩
    have Q := chosen_unique F (s,x,y,z) _ (A,B,C)
      (choose_rep F hInt _ idx) ⟨P,L⟩
    rw [Q]
    exact (cycles_same_set (a,b,c) (A,B,C) cy).symm

theorem triangleSets_nodup (hInt : ∀ c : Int,c≠0→(c:ComplexPair R)≠0) :
    (triangleSets F hInt).Nodup := by
  rw [triangleSets,List.Nodup,List.pairwise_map,List.pairwise_iff_getElem]
  intro i j hi hj ij E
  have D := chosen_sets_injective F hInt _ _ (List.getElem_mem hi) (List.getElem_mem hj) E
  exact (List.pairwise_iff_getElem.mp (indexedChords_nodup (F.Z 1) k) i j hi hj ij) D

theorem triangleSets_length (hInt : ∀ c : Int,c≠0→(c:ComplexPair R)≠0) :
    (triangleSets F hInt).length=k*((2*k+1)^3-(18*k-5+(if k%5=0 then 12 else 0))) := by
  rw [triangleSets,List.length_map]
  exact indexedChords_length (F.Z 1) k F.posK
    (circle_root F.P k F.posK F.zero F.half F.add F.pos) hInt

end EquilateralChord.LiteralCount
