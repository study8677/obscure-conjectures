import FamilyLists

namespace EquilateralChord.CountConcurrent
open Lean.Grind A401089 RootCharacterSum CRTCharacter PolynomialFrobenius EquilateralChord.FullRootClass
open ShiftedPhases ShiftedBlocks FamilyLists
attribute [local instance] Semiring.natCast Ring.intCast
variable {A : Type} [CommRing A]

def perm6 (p : Triple) : List Triple :=
  let (x,y,z) := p
  [(x,y,z),(x,z,y),(y,x,z),(y,z,x),(z,x,y),(z,y,x)]

theorem perm6_length (p : Triple) : (perm6 p).length=6 := by rcases p with ⟨x,y,z⟩; rfl

theorem self_perm6 (p : Triple) : p∈perm6 p := by rcases p with ⟨x,y,z⟩; simp [perm6]

theorem perm6_nodup (p : Triple) (h : Strict p) : (perm6 p).Nodup := by
  rcases p with ⟨x,y,z⟩
  simp only [Strict] at h
  have xy : x≠y := by omega
  have xz : x≠z := by omega
  have yz : y≠z := by omega
  simp [perm6,Prod.mk.injEq,xy,xz,yz,Ne.symm xy,Ne.symm xz,Ne.symm yz]

theorem sorted_exists (q : Triple) : ∃ p, Sorted p ∧ q∈perm6 p := by
  rcases q with ⟨x,y,z⟩
  by_cases hx : x≤y
  · by_cases hy : y≤z
    · exact ⟨(x,y,z),⟨hx,hy⟩,by simp [perm6]⟩
    · by_cases hz : x≤z
      · exact ⟨(x,z,y),⟨hz,by (change z≤y); omega⟩,by simp [perm6]⟩
      · exact ⟨(z,x,y),⟨by (change z≤x); omega,hx⟩,by simp [perm6]⟩
  · by_cases hy : x≤z
    · exact ⟨(y,x,z),⟨by (change y≤x); omega,hy⟩,by simp [perm6]⟩
    · by_cases hz : y≤z
      · exact ⟨(y,z,x),⟨hz,by (change z≤x); omega⟩,by simp [perm6]⟩
      · exact ⟨(z,y,x),⟨by (change z≤y); omega,by (change y≤x); omega⟩,by simp [perm6]⟩

def signature (p : Triple) : Triple :=
  let (x,y,z) := p
  (min x (min y z), x+y+z, max x (max y z))

theorem perm_signature (p q : Triple) (h : q∈perm6 p) : signature p=signature q := by
  rcases p with ⟨x,y,z⟩
  simp only [perm6,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [signature,Prod.mk.injEq] <;> omega

theorem sorted_signature_injective (p q : Triple) (hp : Sorted p) (hq : Sorted q)
    (h : signature p=signature q) : p=q := by
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨a,b,c⟩
  simp only [Sorted] at hp hq
  simp only [signature,Prod.mk.injEq] at h
  simp only [Prod.mk.injEq]
  omega

theorem valid_perm6 (k : Nat) (p q : Triple) (hp : q∈perm6 p) :
    ValidOffsets k p ↔ ValidOffsets k q := by
  rcases p with ⟨x,y,z⟩
  simp only [perm6,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [ValidOffsets,SameParity] <;> omega

def Concurrent (w : A) (k : Nat) (p : Triple) : Prop :=
  sumR (shifted k p.1 p.2.1 p.2.2) (fun j=>w^j)=0

theorem zero_perm6 (w : A) (k : Nat) (p q : Triple) (hp : q∈perm6 p) :
    Concurrent w k p ↔ Concurrent w k q := by
  rcases p with ⟨x,y,z⟩
  simp only [perm6,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Concurrent,shifted_zero_coords] <;> grind

def zeroTriples (k : Nat) : List Triple := (0,0,0)::(representatives k).flatMap perm6

theorem zeroTriples_mem (w : A) (k : Nat) (hk : 0<k)
    (root : IsExactRoot w (12*k))
    (hc : ∀ c : Int,c≠0→(c:A)≠0) (dom : ∀ x y : A,x*y=0→x=0∨y=0) (q : Triple) :
    q∈zeroTriples k ↔ ValidOffsets k q ∧ Concurrent w k q := by
  constructor
  · intro H
    simp only [zeroTriples,List.mem_cons,List.mem_flatMap] at H
    rcases H with rfl|⟨p,hp,hq⟩
    · have V : ValidOffsets k (0,0,0) := by simp [ValidOffsets,SameParity] <;> omega
      exact ⟨V,shifted_classification_backward w k hk root hc dom 0 0 0 V (Or.inl (by decide))⟩
    · have H := representatives_arithmetic k hk p hp
      exact ⟨(valid_perm6 k p q hq).mp H.2.1,
        (zero_perm6 w k p q hq).mp (shifted_classification_backward w k hk root hc dom _ _ _ H.2.1 H.2.2)⟩
  · rintro ⟨V,Z⟩
    obtain ⟨⟨x,y,z⟩,S,mp⟩ := sorted_exists q
    obtain ⟨S1,S2⟩ := S
    have v := (valid_perm6 k _ q mp).mpr V
    have zero := (zero_perm6 w k _ _ mp).mpr Z
    have f := shifted_classification_forward w k hk root hc dom x y z v S1 S2 zero
    rcases (sorted_representatives k hk x y z S1 S2 v).mp f with e|m
    · rw [e] at mp
      exact List.mem_cons.mpr (Or.inl (by simpa [perm6] using mp))
    · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,m,mp⟩)

theorem zeroTriples_nodup (k : Nat) (hk : 0<k) : (zeroTriples k).Nodup := by
  rw [zeroTriples,List.nodup_cons]
  constructor
  · intro h
    obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp h
    have t := (representatives_arithmetic k hk p hp).1
    have pz : p=(0,0,0) := sorted_signature_injective p (0,0,0)
      ⟨Int.le_of_lt t.1,Int.le_of_lt t.2⟩ (by simp [Sorted]) (perm_signature _ _ hq)
    rw [pz] at t
    exact Int.lt_irrefl 0 t.1
  · rw [List.Nodup,List.pairwise_flatMap]
    constructor
    · intro p hp
      exact perm6_nodup p (representatives_arithmetic k hk p hp).1
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj ij a ha b hb e
      subst b
      let p := (representatives k)[i]
      let q := (representatives k)[j]
      have P := (representatives_arithmetic k hk p (List.getElem_mem hi)).1
      have Q := (representatives_arithmetic k hk q (List.getElem_mem hj)).1
      have eq := sorted_signature_injective p q ⟨Int.le_of_lt P.1,Int.le_of_lt P.2⟩
        ⟨Int.le_of_lt Q.1,Int.le_of_lt Q.2⟩ ((perm_signature _ _ ha).trans (perm_signature _ _ hb).symm)
      exact (List.pairwise_iff_getElem.mp (representatives_nodup k hk) i j hi hj ij) eq

theorem flat_perm_length (L : List Triple) : (L.flatMap perm6).length=6*L.length := by
  induction L with
  | nil => rfl
  | cons p l ih => simp [List.flatMap_cons,perm6_length,ih,Nat.mul_succ,Nat.add_comm]

theorem zeroTriples_length (k : Nat) (hk : 0<k) :
    (zeroTriples k).length=18*k-11+(if k%5=0 then 12 else 0) := by
  simp only [zeroTriples,List.length_cons,flat_perm_length,representatives_length]
  by_cases h : k%5=0 <;> simp [h] <;> omega

def surviving (_w : A) (k : Nat) : List Triple :=
  (eligibleTriples k).filter (fun p=>!(zeroTriples k).contains p)

theorem surviving_exact (w : A) (k : Nat) (hk : 0<k) (root : IsExactRoot w (12*k))
    (hc : ∀ c : Int,c≠0→(c:A)≠0) (dom : ∀ x y : A,x*y=0→x=0∨y=0) (q : Triple) :
    q∈surviving w k ↔ ValidOffsets k q ∧ ¬Concurrent w k q := by
  simp only [surviving,List.mem_filter,Bool.not_eq_true',eligibleTriples_exact]
  have m := zeroTriples_mem w k hk root hc dom q
  have c := List.contains_iff_mem (as:=zeroTriples k) (a:=q)
  by_cases e : (zeroTriples k).contains q
  · have z := m.mp (c.mp e)
    simp [z.2,c.mp e]
  · have nz : ¬q∈zeroTriples k := fun z=>e (c.mpr z)
    have n := Bool.eq_false_iff.mpr e
    simp only [n,and_true]
    exact ⟨fun v=>⟨v,fun z=>nz (m.mpr ⟨v,z⟩)⟩,And.left⟩

theorem surviving_length (w : A) (k : Nat) (hk : 0<k) (root : IsExactRoot w (12*k))
    (hc : ∀ c : Int,c≠0→(c:A)≠0) (dom : ∀ x y : A,x*y=0→x=0∨y=0) :
    (surviving w k).length=(2*k+1)^3-(18*k-5+(if k%5=0 then 12 else 0)) := by
  let p := fun q : Triple => (zeroTriples k).contains q
  have P : ((eligibleTriples k).filter p).Perm (zeroTriples k) := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (eligibleTriples_nodup k)) (zeroTriples_nodup k hk)).mpr
    intro q
    simp only [List.mem_filter,p,List.contains_iff_mem,eligibleTriples_exact]
    exact ⟨And.right,fun m=>⟨((zeroTriples_mem w k hk root hc dom q).mp m).1,m⟩⟩
  have E := filter_partition_length (eligibleTriples k) p
  rw [P.length_eq,zeroTriples_length k hk,eligibleTriples_length k hk] at E
  change _ + (surviving w k).length = _ at E
  by_cases h : k%5=0 <;> simp [h] at * <;> omega

end EquilateralChord.CountConcurrent
