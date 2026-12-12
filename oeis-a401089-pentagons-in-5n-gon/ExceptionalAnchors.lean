import EvenPartition

namespace A401089.ExceptionalAnchors
open Lean.Grind RationalCauchy EvenExceptionalGeometry OrbitComplement PentagonEvenOrbit EvenPartition

theorem scaled_parity_iff (b : Nat) (s : Int) (t : List Nat) (ht : t∈expected 3) :
    (∀ j : Int, (liftOffsets b t j)%2=s%2) ↔
      (if b%2=0 then s%2=0 else ∀ u∈t, ((u%2:Nat):Int)=s%2) := by
  obtain ⟨a,c,d,f,g,hT⟩ := shape_expected t ht
  have atIndex (k : Nat) (hk : k<5) : liftOffsets b t (k:Int)=((b*t[k]!:Nat):Int) := by
    unfold liftOffsets; rw [show ((k:Int)%5).toNat=k by omega]
  have productParity (v : Nat) :
      (((b*v : Nat):Int)%2)= if b%2=0 then 0 else ((v%2:Nat):Int) := by
    have h : (b*v)%2=(b%2)*(v%2)%2 := Nat.mul_mod b v 2
    have e : (((b*v)%2:Nat):Int)=((b*v:Nat):Int)%2 := by omega
    rw [← e,h]
    by_cases H : b%2=0
    · simp [H]
    · have Q : b%2=1 := by omega
      simp [Q]
  constructor
  · intro h
    by_cases hb : b%2=0
    · rw [ite_eq_left hb]
      have h0 := h 0
      have P := atIndex 0 (by decide)
      rw [show ((0:Nat):Int)=0 by rfl] at P
      rw [P,productParity,ite_eq_left hb] at h0
      exact h0.symm
    · rw [ite_eq_right hb]
      intro u hu
      obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hu
      have hK : k<5 := by rw [hT] at hk; exact hk
      have hp := h (k:Int)
      rw [atIndex k hK,productParity,ite_eq_right hb,getElem!_pos t k hk,he] at hp
      exact hp
  · intro h j
    let k := (j%5).toNat
    have hk : k<t.length := by
      have H := Int.emod_lt_of_pos j (by decide : (0:Int)<5)
      rw [hT]
      change k<5
      omega
    unfold liftOffsets
    rw [productParity]
    by_cases hb : b%2=0
    · rw [ite_eq_left hb]
      exact (show s%2=0 from by rwa [ite_eq_left hb] at h).symm
    · rw [ite_eq_right hb] at h ⊢
      rw [getElem!_pos t k hk]
      exact h _ (List.getElem_mem hk)

noncomputable def positiveAt (P : Int→Completion×Completion) (b p : Nat) : List (List Nat) :=
  if b%2=0 then (if p=0 then (expected 3).filter (selector P b) else [])
  else (parityList p).filter (selector P b)

theorem positiveAt_total (P : Int→Completion×Completion) (b : Nat)
    (hc : ((parityList 0).filter (selector P b)).length=20 ∧
      ((parityList 1).filter (selector P b)).length=5 ∧
      ((expected 3).filter (selector P b)).length=45) :
    (positiveAt P b 0).length+(positiveAt P b 1).length=(if b%2=0 then 45 else 25) := by
  by_cases hb : b%2=0 <;> simp [positiveAt,hb,hc.1,hc.2.1,hc.2.2]


theorem positiveAt_member (P : Int→Completion×Completion) (b : Nat) (s : Int) (t : List Nat) :
    t∈positiveAt P b (s%2).toNat ↔ t∈expected 3 ∧
      0<geometricMean P b t ∧ (∀ j:Int,(liftOffsets b t j)%2=s%2) := by
  have hnon : 0≤s%2 := Int.emod_nonneg _ (by decide)
  have cast : ((s%2).toNat:Int)=s%2 := Int.toNat_of_nonneg hnon
  have p0 : (s%2).toNat=0 ↔ s%2=0 := by omega
  have pTest (u : Nat) : u%2=(s%2).toNat ↔ ((u%2:Nat):Int)=s%2 := by omega
  by_cases hb : b%2=0
  · by_cases hp : s%2=0
    · simp only [positiveAt,hb,ite_true,p0.mpr hp,List.mem_filter,selector_spec]
      constructor
      · rintro ⟨H,M⟩
        exact ⟨H,M,(scaled_parity_iff b s t H).mpr (by simp [hb,hp])⟩
      · rintro ⟨H,M,_⟩
        exact ⟨H,M⟩
    · have hpn : (s%2).toNat≠0 := fun h => hp (p0.mp h)
      simp only [positiveAt,hb,ite_true,hpn,ite_false,List.not_mem_nil,false_iff]
      rintro ⟨H,_,E⟩
      have hh := (scaled_parity_iff b s t H).mp E
      exact hp (by simpa [hb] using hh)
  · simp only [positiveAt,hb,ite_false,parityList,List.mem_filter,selector_spec,
      List.all_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨⟨H,F⟩,M⟩
      refine ⟨H,M,(scaled_parity_iff b s t H).mpr ?_⟩
      rw [ite_eq_right hb]
      exact fun u hu => (pTest u).mp (F u hu)
    · rintro ⟨H,M,E⟩
      have eq := (scaled_parity_iff b s t H).mp E
      rw [ite_eq_right hb] at eq
      exact ⟨⟨H,fun u hu => (pTest u).mpr (eq u hu)⟩,M⟩

end A401089.ExceptionalAnchors
