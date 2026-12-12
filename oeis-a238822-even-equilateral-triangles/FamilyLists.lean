import FullRootClass

namespace EquilateralChord.FamilyLists
open Lean.Grind ScaleAdmissible

def pairRep (i : Nat) : Triple := (-2*((i:Int)+1),0,2*((i:Int)+1))
def cycleRep (k : Nat) (x : Int) : Triple := (x,-2*(k:Int)-x,x+4*(k:Int))
def exceptionalRep (k : Nat) : List Triple :=
  if k%5=0 then
    let t := (k:Int)/5
    [(-9*t,3*t,5*t),(-5*t,-3*t,9*t)]
  else []

def pairs (k : Nat) : List Triple := (List.range k).map pairRep
def cyclesA (k : Nat) : List Triple :=
  (List.range (k-1)).map (fun i : Nat=>cycleRep k (-3*(k:Int)+1+(i:Int)))
def cyclesB (k : Nat) : List Triple :=
  (List.range (k-1)).map (fun i : Nat=>cycleRep k (-2*(k:Int)+1+(i:Int)))
def representatives (k : Nat) : List Triple :=
  pairs k ++ cyclesA k ++ cyclesB k ++ exceptionalRep k

def Strict (t : Triple) : Prop := t.1<t.2.1 ∧ t.2.1<t.2.2
def Sorted (t : Triple) : Prop := t.1≤t.2.1 ∧ t.2.1≤t.2.2

theorem pair_mem (k : Nat) (x y z : Int) :
    (x,y,z)∈pairs k ↔ y=0 ∧ x+z=0 ∧ z%2=0 ∧ 0<z ∧ z≤2*(k:Int) := by
  simp only [pairs,List.mem_map,List.mem_range,pairRep,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,eq⟩
    omega
  · intro h
    refine ⟨(z/2-1).toNat,?_,?_⟩
    · omega
    · omega

theorem cyclesA_mem (k : Nat) (x y z : Int) :
    (x,y,z)∈cyclesA k ↔ z-x=4*(k:Int) ∧ y= -2*(k:Int)-x ∧ -3*(k:Int)<x ∧ x< -2*(k:Int) := by
  simp only [cyclesA,List.mem_map,List.mem_range,cycleRep,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,eq⟩
    omega
  · intro h
    refine ⟨(x+3*k-1).toNat,?_,?_⟩
    · omega
    · omega

theorem cyclesB_mem (k : Nat) (x y z : Int) :
    (x,y,z)∈cyclesB k ↔ z-x=4*(k:Int) ∧ y= -2*(k:Int)-x ∧ -2*(k:Int)<x ∧ x< -(k:Int) := by
  simp only [cyclesB,List.mem_map,List.mem_range,cycleRep,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,eq⟩
    omega
  · intro h
    refine ⟨(x+2*k-1).toNat,?_,?_⟩
    · omega
    · omega

theorem exceptional_mem (k : Nat) (x y z : Int) :
    (x,y,z)∈exceptionalRep k ↔
      (k:Int)%5=0 ∧
        ((x= -9*((k:Int)/5) ∧ y=3*((k:Int)/5) ∧ z=5*((k:Int)/5)) ∨
         (x= -5*((k:Int)/5) ∧ y= -3*((k:Int)/5) ∧ z=9*((k:Int)/5))) := by
  by_cases h : k%5=0
  · have h' : (k:Int)%5=0 := by omega
    simp only [exceptionalRep,h,h',ite_true,true_and,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  · have h' : (k:Int)%5≠0 := by omega
    simp [exceptionalRep,h,h']

theorem sorted_representatives (k : Nat) (hk : 0<k) (x y z : Int)
    (_hxy : x≤y) (hyz : y≤z) (valid : ValidOffsets k (x,y,z)) :
    RawFamilies k x y z ↔ (x,y,z)=(0,0,0) ∨ (x,y,z)∈representatives k := by
  rw [show representatives k=(pairs k++cyclesA k++cyclesB k)++exceptionalRep k from rfl]
  simp only [List.mem_append,Prod.mk.injEq]
  rw [pair_mem,cyclesA_mem,cyclesB_mem,exceptional_mem]
  simp only [RawFamilies]
  have vx := valid.2.1
  have pp : x%2=z%2 := valid.1.2
  have pq : x%2=y%2 := valid.1.1
  have s : y+z≤2*(k:Int) := by simp only [ValidOffsets] at valid; omega
  constructor
  · intro f
    rcases f with f|f|f
    · by_cases hz : z=0
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (Or.inl (Or.inl (by omega))))
    · by_cases e : x= -2*(k:Int)
      · exact Or.inr (Or.inl (Or.inl (Or.inl (by omega))))
      · by_cases l : x< -2*(k:Int)
        · exact Or.inr (Or.inl (Or.inl (Or.inr (by omega))))
        · exact Or.inr (Or.inl (Or.inr (by
            have zHi : z<3*(k:Int) := by simp only [ValidOffsets] at valid; omega
            omega)))
    · exact Or.inr (Or.inr f)
  · intro f
    rcases f with f|(((f|f)|f)|f)
    · exact Or.inl (by omega)
    · exact Or.inl ⟨f.1,f.2.1⟩
    · exact Or.inr (Or.inl ⟨f.1,f.2.1⟩)
    · exact Or.inr (Or.inl ⟨f.1,f.2.1⟩)
    · exact Or.inr (Or.inr f)

theorem representatives_arithmetic (k : Nat) (hk : 0<k) (p : Triple)
    (h : p∈representatives k) :
    Strict p ∧ ValidOffsets k p ∧ RawFamilies k p.1 p.2.1 p.2.2 := by
  rcases p with ⟨x,y,z⟩
  simp only [representatives,List.mem_append,pair_mem,cyclesA_mem,cyclesB_mem,exceptional_mem] at h
  simp only [Strict,ValidOffsets,SameParity,RawFamilies]
  rcases h with ((h|h)|h)|⟨h,e|e⟩ <;> omega

theorem append_nodup {α : Type} (L K : List α) (hl : L.Nodup) (hk : K.Nodup)
    (sep : ∀ a∈L,∀ b∈K,a≠b) : (L++K).Nodup := by
  rw [List.Nodup,List.pairwise_append]
  exact ⟨hl,hk,sep⟩

theorem representatives_nodup (k : Nat) (hk : 0<k) : (representatives k).Nodup := by
  unfold representatives
  apply append_nodup
  · apply append_nodup
    · apply append_nodup
      · rw [pairs,List.Nodup,List.pairwise_map]
        exact List.nodup_range.imp (fun ne e=>ne (by have h := congrArg Prod.fst e; simp [pairRep] at h; omega))
      · rw [cyclesA,List.Nodup,List.pairwise_map]
        exact List.nodup_range.imp (fun ne e=>ne (by have h := congrArg Prod.fst e; simp [cycleRep] at h; omega))
      · intro a ha b hb e
        subst b
        rcases a with ⟨x,y,z⟩
        rw [pair_mem] at ha
        rw [cyclesA_mem] at hb
        omega
    · rw [cyclesB,List.Nodup,List.pairwise_map]
      exact List.nodup_range.imp (fun ne e=>ne (by have h := congrArg Prod.fst e; simp [cycleRep] at h; omega))
    · intro a ha b hb e
      subst b
      rcases a with ⟨x,y,z⟩
      simp only [List.mem_append,pair_mem,cyclesA_mem] at ha
      rw [cyclesB_mem] at hb
      omega
  · by_cases h : k%5=0
    · have ne : -9*((k:Int)/5)≠ -5*((k:Int)/5) := by omega
      simp [exceptionalRep,h,Prod.mk.injEq,ne]
    · simp [exceptionalRep,h]
  · intro a ha b hb e
    subst b
    rcases a with ⟨x,y,z⟩
    simp only [List.mem_append,pair_mem,cyclesA_mem,cyclesB_mem] at ha
    rw [exceptional_mem] at hb
    omega

theorem representatives_length (k : Nat) :
    (representatives k).length=k+(k-1)+(k-1)+(if k%5=0 then 2 else 0) := by
  simp only [representatives,pairs,cyclesA,cyclesB,List.length_append,List.length_map,List.length_range]
  by_cases h : k%5=0 <;> simp [exceptionalRep,h]

end EquilateralChord.FamilyLists
