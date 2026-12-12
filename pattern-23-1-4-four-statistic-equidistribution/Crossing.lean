import Std

namespace PoweredCatalan.Crossing

def atD (w : List Nat) (i : Nat) : Nat := w[i]?.getD 0

def Occurs (w : List Nat) : Prop :=
  ∃ i j k : Nat, i+1 < j ∧ j < k ∧ k < w.length ∧
    atD w j < atD w i ∧ atD w i < atD w (i+1) ∧ atD w (i+1) < atD w k

def Crosses (L R : List Nat) : Prop :=
  ∃ i k : Nat, i+1 < L.length ∧ k < R.length ∧
    atD L i < atD L (i+1) ∧ atD L (i+1) < atD R k

theorem at_left (L R : List Nat) (i : Nat) (h : i<L.length) :
    atD (L ++ 0::R) i = atD L i := by
  unfold atD
  rw [List.getElem?_append_left h]

theorem at_mid (L R : List Nat) :
    atD (L ++ 0::R) L.length = 0 := by
  unfold atD
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem at_right (L R : List Nat) (i : Nat) (h : L.length < i) :
    atD (L ++ 0::R) i = atD R (i-(L.length+1)) := by
  unfold atD
  rw [List.getElem?_append_right (Nat.le_of_lt h)]
  have he : i-L.length = (i-(L.length+1))+1 := by omega
  rw [he, List.getElem?_cons_succ]

theorem occurs_split (L R : List Nat) (posL : ∀ i, i<L.length → 0<atD L i) :
    Occurs (L ++ 0::R) ↔ Occurs L ∨ Occurs R ∨ Crosses L R := by
  have len : (L ++ 0::R).length = L.length+1+R.length := by simp; omega
  constructor
  · rintro ⟨i,j,k,hij,hjk,hk,ha,hb,hc⟩
    rw [len] at hk
    by_cases hleft : i+1<L.length
    · rw [at_left L R i (by omega)] at ha hb
      rw [at_left L R (i+1) hleft] at hb hc
      by_cases hkl : k<L.length
      · rw [at_left L R j (by omega)] at ha
        rw [at_left L R k hkl] at hc
        exact Or.inl ⟨i,j,k,hij,hjk,hkl,ha,hb,hc⟩
      · have hkr : L.length<k := by
          by_cases hn : L.length<k
          · exact hn
          · have he : k=L.length := by omega
            rw [he,at_mid] at hc
            omega
        rw [at_right L R k hkr] at hc
        exact Or.inr (Or.inr ⟨i,k-(L.length+1),hleft,by omega,hb,hc⟩)
    · have hi : L.length<i := by
        by_cases hn : L.length<i
        · exact hn
        · by_cases he : i=L.length
          · rw [he, at_mid] at ha
            omega
          · have he' : i+1=L.length := by omega
            rw [he', at_mid] at hb
            omega
      rw [at_right L R j (by omega), at_right L R i hi] at ha
      rw [at_right L R i hi, at_right L R (i+1) (by omega)] at hb
      rw [at_right L R (i+1) (by omega), at_right L R k (by omega)] at hc
      have hs : i+1-(L.length+1)=(i-(L.length+1))+1 := by omega
      rw [hs] at hb hc
      exact Or.inr (Or.inl ⟨i-(L.length+1), j-(L.length+1), k-(L.length+1),
        by omega, by omega, by omega, ha,hb,hc⟩)
  · rintro (hl | hr | hx)
    · rcases hl with ⟨i,j,k,hij,hjk,hk,ha,hb,hc⟩
      refine ⟨i,j,k,hij,hjk,by omega,?_,?_,?_⟩
      · rwa [at_left L R j (by omega), at_left L R i (by omega)]
      · rwa [at_left L R i (by omega), at_left L R (i+1) (by omega)]
      · rwa [at_left L R (i+1) (by omega), at_left L R k hk]
    · rcases hr with ⟨i,j,k,hij,hjk,hk,ha,hb,hc⟩
      let m := L.length+1
      refine ⟨m+i,m+j,m+k,by omega,by omega,by omega,?_,?_,?_⟩
      · rw [at_right L R (m+j) (by omega), at_right L R (m+i) (by omega)]
        simpa [m] using ha
      · rw [at_right L R (m+i) (by omega), at_right L R (m+i+1) (by omega)]
        have h : m+i+1-(L.length+1)=i+1 := by omega
        rw [h]
        simpa [m] using hb
      · rw [at_right L R (m+i+1) (by omega), at_right L R (m+k) (by omega)]
        have h : m+i+1-(L.length+1)=i+1 := by omega
        rw [h]
        simpa [m] using hc
    · rcases hx with ⟨i,k,hi,hk,ha,hb⟩
      let m := L.length+1
      refine ⟨i,L.length,m+k,by omega,by omega,by omega,?_,?_,?_⟩
      · rw [at_mid,at_left L R i (by omega)]
        exact posL i (by omega)
      · rwa [at_left L R i (by omega), at_left L R (i+1) hi]
      · rw [at_left L R (i+1) hi,at_right L R (m+k) (by omega)]
        simpa [m] using hb

end PoweredCatalan.Crossing
