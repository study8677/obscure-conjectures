import InversionGrowth
import InversionRecords
import PromotionMask

namespace PoweredCatalan.InversionGrowth

def zeros (n : Nat) (e : Seq) : List Nat :=
  (List.range n).filter fun i => e i == 0

def zeroAt (n : Nat) (e : Seq) (i : Nat) : Nat :=
  (zeros n e)[i]?.getD 0

theorem mem_zeros (n : Nat) (e : Seq) (i : Nat) :
    i ∈ zeros n e ↔ i<n ∧ e i=0 := by simp [zeros]

theorem zeroAt_in (n : Nat) (e : Seq) (i : Nat)
    (hi : i<(zeros n e).length) : zeroAt n e i ∈ zeros n e := by
  simp [zeroAt,List.getElem?_eq_getElem hi,List.getElem_mem]

theorem zeroAt_surj (n : Nat) (e : Seq) (i : Nat) (h : i ∈ zeros n e) :
    ∃ j, j<(zeros n e).length ∧ zeroAt n e j=i := by
  obtain ⟨j,hj,he⟩ := List.getElem_of_mem h
  exact ⟨j,hj,by simpa [zeroAt,List.getElem?_eq_getElem hj] using he⟩

theorem zeroAt_lt (n : Nat) (e : Seq) (i j : Nat)
    (hi : i<(zeros n e).length) (hj : j<(zeros n e).length) :
    zeroAt n e i < zeroAt n e j ↔ i<j := by
  have ordered : List.Pairwise (fun x y => x<y) (zeros n e) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  have lt : ∀ a b, a<(zeros n e).length → b<(zeros n e).length →
      a<b → zeroAt n e a < zeroAt n e b := by
    intro a b ha hb hab
    simpa [zeroAt,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
      using (List.pairwise_iff_getElem.mp ordered) a b ha hb hab
  constructor
  · intro h
    by_cases h1 : i<j
    · exact h1
    · by_cases eq : i=j
      · subst j; omega
      · have l := lt j i hj hi (by omega)
        omega
  · exact lt i j hi hj

def orderedMask (n : Nat) (e : Seq) (pm : Nat → Bool) (j : Nat) : Prop :=
  pm (zeroAt n e j) = true

theorem legal_ordered (n : Nat) (e : Seq) (pm : Nat → Bool) :
    Legal n e pm ↔
      PoweredCatalan.PromotionMask.LegalMask (zeros n e).length (orderedMask n e pm) := by
  constructor
  · intro h a b c hAB hBC hC pa pb
    have ha : a<(zeros n e).length := by omega
    have hb : b<(zeros n e).length := by omega
    have ha' := (mem_zeros n e _).mp (zeroAt_in n e a ha)
    have hb' := (mem_zeros n e _).mp (zeroAt_in n e b hb)
    have hc' := (mem_zeros n e _).mp (zeroAt_in n e c hC)
    exact h _ _ _ ((zeroAt_lt n e a b ha hb).mpr hAB)
      ((zeroAt_lt n e b c hb hC).mpr hBC) hc'.1 ha'.2 hb'.2 hc'.2 pa pb
  · intro h i j k hIJ hJK hK zi zj zk pi pj
    obtain ⟨a,ha,hi⟩ := zeroAt_surj n e i ((mem_zeros n e i).mpr ⟨by omega,zi⟩)
    obtain ⟨b,hb,hj⟩ := zeroAt_surj n e j ((mem_zeros n e j).mpr ⟨by omega,zj⟩)
    obtain ⟨c,hc,hk⟩ := zeroAt_surj n e k ((mem_zeros n e k).mpr ⟨hK,zk⟩)
    have hab : a<b := (zeroAt_lt n e a b ha hb).mp (by rwa [hi,hj])
    have hbc : b<c := (zeroAt_lt n e b c hb hc).mp (by rwa [hj,hk])
    have hpa : orderedMask n e pm a := by simpa only [orderedMask,hi] using pi
    have hpb : orderedMask n e pm b := by simpa only [orderedMask,hj] using pj
    have hpc := h a b c hab hbc hc hpa hpb
    simpa only [orderedMask,hk] using hpc

theorem promotion_normal_form (n : Nat) (e : Seq) (pm : Nat → Bool) :
    Legal n e pm ↔ PoweredCatalan.PromotionMask.Normal
      (zeros n e).length (orderedMask n e pm) :=
  (legal_ordered n e pm).trans (PoweredCatalan.PromotionMask.legal_normal _ _)

theorem last_zero_at (n : Nat) (e : Seq) (hs : (zeros n e).length > 0) :
    LastZero n e (zeroAt n e ((zeros n e).length-1)) := by
  let j := (zeros n e).length-1
  have hj : j<(zeros n e).length := by dsimp [j]; omega
  constructor
  · exact ((mem_zeros n e _).mp (zeroAt_in n e j hj)).2
  · intro x h1 h2 h0
    obtain ⟨i,hi,he⟩ := zeroAt_surj n e x ((mem_zeros n e x).mpr ⟨h2,h0⟩)
    have hh : j<i := (zeroAt_lt n e j i hj hi).mp (by rwa [he])
    dsimp [j] at hh
    omega

end PoweredCatalan.InversionGrowth
