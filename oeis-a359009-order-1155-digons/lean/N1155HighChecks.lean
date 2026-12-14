import N1155RootCheck00
import N1155RootCheck01
import N1155RootCheck02
import N1155RootCheck03
import N1155RootCheck04
import N1155RootCheck05
import N1155RootCheck06
import N1155RootCheck07
import N1155RootCheck08
import N1155RootCheck09
import N1155RootCheck10
import N1155RootCheck11
import N1155RootCheck12
namespace N1155
open IntCap A359AllOrder
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem highCombinedPointwise (k : Nat) (hk : k < 1155) : highCombinedCheck k = true := by
  by_cases h0 : k < 96
  · exact List.all_eq_true.mp checked00 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : k < 192
  · exact List.all_eq_true.mp checked01 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : k < 288
  · exact List.all_eq_true.mp checked02 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : k < 384
  · exact List.all_eq_true.mp checked03 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : k < 480
  · exact List.all_eq_true.mp checked04 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : k < 576
  · exact List.all_eq_true.mp checked05 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : k < 672
  · exact List.all_eq_true.mp checked06 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h7 : k < 768
  · exact List.all_eq_true.mp checked07 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h8 : k < 864
  · exact List.all_eq_true.mp checked08 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h9 : k < 960
  · exact List.all_eq_true.mp checked09 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h10 : k < 1056
  · exact List.all_eq_true.mp checked10 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h11 : k < 1152
  · exact List.all_eq_true.mp checked11 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp checked12 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
theorem recurrenceChecked : (List.range 1155).all (rootNextCheck seedScale highTable) = true := by
  refine List.all_eq_true.mpr (fun k hk => ?_)
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (highCombinedPointwise k (List.mem_range.mp hk))).1).1

theorem refinementChecked (k : Nat) (h : k < 1155) : refinementCheck k = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (highCombinedPointwise k h)).1).2

theorem noEarlyOne (k : Nat) (h0 : 0 < k) (h : k < 1155) : (highTable k).x.hi < seedScale := by
  have c := (Bool.and_eq_true_iff.mp (highCombinedPointwise k h)).2
  simpa [show k ≠ 0 by omega] using c
  
theorem firstRow : highTable 1 = seedBox := by rfl
theorem rowZero : highTable 0 = ⟨⟨seedScale,seedScale⟩,⟨0,0⟩⟩ := by rfl
theorem lastPositive : 0 < (highTable 1155).x.lo := by decide +kernel

#print axioms recurrenceChecked
#print axioms refinementChecked
#print axioms noEarlyOne
end N1155
