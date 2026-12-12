import Crossing

namespace PoweredCatalan.Crossing

theorem min_at_left (sep : Nat) (L R : List Nat) (i : Nat) (h : i<L.length) :
    atD (L ++ sep::R) i = atD L i := by
  unfold atD
  rw [List.getElem?_append_left h]

theorem min_at_mid (sep : Nat) (L R : List Nat) :
    atD (L ++ sep::R) L.length = sep := by
  unfold atD
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem min_at_right (sep : Nat) (L R : List Nat) (i : Nat) (h : L.length < i) :
    atD (L ++ sep::R) i = atD R (i-(L.length+1)) := by
  unfold atD
  rw [List.getElem?_append_right (Nat.le_of_lt h)]
  have he : i-L.length = (i-(L.length+1))+1 := by omega
  rw [he, List.getElem?_cons_succ]

theorem occurs_split_min (sep : Nat) (L R : List Nat)
    (posL : ∀ i, i<L.length → sep<atD L i)
    (posR : ∀ i, i<R.length → sep<atD R i) :
    Occurs (L ++ sep::R) ↔ Occurs L ∨ Occurs R ∨ Crosses L R := by
  have len : (L ++ sep::R).length = L.length+1+R.length := by simp; omega
  constructor
  · rintro ⟨i,j,k,hij,hjk,hk,ha,hb,hc⟩
    rw [len] at hk
    by_cases hleft : i+1<L.length
    · rw [min_at_left sep L R i (by omega)] at ha hb
      rw [min_at_left sep L R (i+1) hleft] at hb hc
      by_cases hkl : k<L.length
      · rw [min_at_left sep L R j (by omega)] at ha
        rw [min_at_left sep L R k hkl] at hc
        exact Or.inl ⟨i,j,k,hij,hjk,hkl,ha,hb,hc⟩
      · have hkr : L.length<k := by
          by_cases hn : L.length<k
          · exact hn
          · have he : k=L.length := by omega
            rw [he,min_at_mid] at hc
            have hh := posL (i+1) hleft
            omega
        rw [min_at_right sep L R k hkr] at hc
        exact Or.inr (Or.inr ⟨i,k-(L.length+1),hleft,by omega,hb,hc⟩)
    · have hi : L.length<i := by
        by_cases hn : L.length<i
        · exact hn
        · by_cases he : i=L.length
          · rw [he, min_at_mid] at ha
            rw [min_at_right sep L R j (by omega)] at ha
            have hh := posR (j-(L.length+1)) (by omega)
            omega
          · have he' : i+1=L.length := by omega
            rw [he', min_at_mid] at hb
            rw [min_at_left sep L R i (by omega)] at hb
            have hh := posL i (by omega)
            omega
      rw [min_at_right sep L R j (by omega), min_at_right sep L R i hi] at ha
      rw [min_at_right sep L R i hi, min_at_right sep L R (i+1) (by omega)] at hb
      rw [min_at_right sep L R (i+1) (by omega), min_at_right sep L R k (by omega)] at hc
      have hs : i+1-(L.length+1)=(i-(L.length+1))+1 := by omega
      rw [hs] at hb hc
      exact Or.inr (Or.inl ⟨i-(L.length+1), j-(L.length+1), k-(L.length+1),
        by omega, by omega, by omega, ha,hb,hc⟩)
  · rintro (hl | hr | hx)
    · rcases hl with ⟨i,j,k,hij,hjk,hk,ha,hb,hc⟩
      refine ⟨i,j,k,hij,hjk,by omega,?_,?_,?_⟩
      · rwa [min_at_left sep L R j (by omega), min_at_left sep L R i (by omega)]
      · rwa [min_at_left sep L R i (by omega), min_at_left sep L R (i+1) (by omega)]
      · rwa [min_at_left sep L R (i+1) (by omega), min_at_left sep L R k hk]
    · rcases hr with ⟨i,j,k,hij,hjk,hk,ha,hb,hc⟩
      let m := L.length+1
      refine ⟨m+i,m+j,m+k,by omega,by omega,by omega,?_,?_,?_⟩
      · rw [min_at_right sep L R (m+j) (by omega), min_at_right sep L R (m+i) (by omega)]
        simpa [m] using ha
      · rw [min_at_right sep L R (m+i) (by omega), min_at_right sep L R (m+i+1) (by omega)]
        have h : m+i+1-(L.length+1)=i+1 := by omega
        rw [h]
        simpa [m] using hb
      · rw [min_at_right sep L R (m+i+1) (by omega), min_at_right sep L R (m+k) (by omega)]
        have h : m+i+1-(L.length+1)=i+1 := by omega
        rw [h]
        simpa [m] using hc
    · rcases hx with ⟨i,k,hi,hk,ha,hb⟩
      let m := L.length+1
      refine ⟨i,L.length,m+k,by omega,by omega,by omega,?_,?_,?_⟩
      · rw [min_at_mid,min_at_left sep L R i (by omega)]
        exact posL i (by omega)
      · rwa [min_at_left sep L R i (by omega), min_at_left sep L R (i+1) hi]
      · rw [min_at_left sep L R (i+1) hi,min_at_right sep L R (m+k) (by omega)]
        simpa [m] using hb

end PoweredCatalan.Crossing
