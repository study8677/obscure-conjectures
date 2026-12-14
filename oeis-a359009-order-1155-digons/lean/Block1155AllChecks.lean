import Block1155Chunk00
import Block1155Chunk01
import Block1155Chunk02
import Block1155Chunk03
import Block1155Chunk04
import Block1155Chunk05
import Block1155Chunk06
import Block1155Chunk07
import Block1155Chunk08
import Block1155Chunk09
import Block1155Chunk10
import Block1155Chunk11
import Block1155Chunk12
import Block1155Chunk13
import Block1155Chunk14
import Block1155Chunk15
import Block1155Chunk16
import Block1155Chunk17
import Block1155Chunk18
import Block1155Chunk19
import Block1155Chunk20
import Block1155Chunk21
import Block1155Chunk22
import Block1155Chunk23
import Block1155Chunk24
import Block1155Chunk25
import Block1155Chunk26
import Block1155Chunk27
import Block1155Chunk28
import Block1155Chunk29
import Block1155Chunk30
import Block1155Chunk31
import Block1155Chunk32
import Block1155Chunk33
import Block1155Chunk34
import Block1155Chunk35
import Block1155Chunk36
import Block1155Chunk37
import Block1155Chunk38
import Block1155Chunk39
import Block1155Chunk40
import Block1155Chunk41
import Block1155Chunk42
import Block1155Chunk43
import Block1155Chunk44
import Block1155Chunk45
import Block1155Chunk46
import Block1155Chunk47
import Block1155Chunk48
namespace A359AllOrder
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem block1155Checked (k : Nat) (h0 : 0 < k) (hk : k ≤ 577) : blockChecker1155 k = true := by
  by_cases h0 : k < 13
  · exact List.all_eq_true.mp block1155Chunk00 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : k < 25
  · exact List.all_eq_true.mp block1155Chunk01 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : k < 37
  · exact List.all_eq_true.mp block1155Chunk02 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : k < 49
  · exact List.all_eq_true.mp block1155Chunk03 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : k < 61
  · exact List.all_eq_true.mp block1155Chunk04 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : k < 73
  · exact List.all_eq_true.mp block1155Chunk05 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : k < 85
  · exact List.all_eq_true.mp block1155Chunk06 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h7 : k < 97
  · exact List.all_eq_true.mp block1155Chunk07 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h8 : k < 109
  · exact List.all_eq_true.mp block1155Chunk08 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h9 : k < 121
  · exact List.all_eq_true.mp block1155Chunk09 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h10 : k < 133
  · exact List.all_eq_true.mp block1155Chunk10 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h11 : k < 145
  · exact List.all_eq_true.mp block1155Chunk11 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h12 : k < 157
  · exact List.all_eq_true.mp block1155Chunk12 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h13 : k < 169
  · exact List.all_eq_true.mp block1155Chunk13 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h14 : k < 181
  · exact List.all_eq_true.mp block1155Chunk14 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h15 : k < 193
  · exact List.all_eq_true.mp block1155Chunk15 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h16 : k < 205
  · exact List.all_eq_true.mp block1155Chunk16 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h17 : k < 217
  · exact List.all_eq_true.mp block1155Chunk17 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h18 : k < 229
  · exact List.all_eq_true.mp block1155Chunk18 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h19 : k < 241
  · exact List.all_eq_true.mp block1155Chunk19 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h20 : k < 253
  · exact List.all_eq_true.mp block1155Chunk20 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h21 : k < 265
  · exact List.all_eq_true.mp block1155Chunk21 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h22 : k < 277
  · exact List.all_eq_true.mp block1155Chunk22 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h23 : k < 289
  · exact List.all_eq_true.mp block1155Chunk23 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h24 : k < 301
  · exact List.all_eq_true.mp block1155Chunk24 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h25 : k < 313
  · exact List.all_eq_true.mp block1155Chunk25 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h26 : k < 325
  · exact List.all_eq_true.mp block1155Chunk26 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h27 : k < 337
  · exact List.all_eq_true.mp block1155Chunk27 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h28 : k < 349
  · exact List.all_eq_true.mp block1155Chunk28 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h29 : k < 361
  · exact List.all_eq_true.mp block1155Chunk29 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h30 : k < 373
  · exact List.all_eq_true.mp block1155Chunk30 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h31 : k < 385
  · exact List.all_eq_true.mp block1155Chunk31 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h32 : k < 397
  · exact List.all_eq_true.mp block1155Chunk32 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h33 : k < 409
  · exact List.all_eq_true.mp block1155Chunk33 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h34 : k < 421
  · exact List.all_eq_true.mp block1155Chunk34 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h35 : k < 433
  · exact List.all_eq_true.mp block1155Chunk35 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h36 : k < 445
  · exact List.all_eq_true.mp block1155Chunk36 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h37 : k < 457
  · exact List.all_eq_true.mp block1155Chunk37 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h38 : k < 469
  · exact List.all_eq_true.mp block1155Chunk38 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h39 : k < 481
  · exact List.all_eq_true.mp block1155Chunk39 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h40 : k < 493
  · exact List.all_eq_true.mp block1155Chunk40 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h41 : k < 505
  · exact List.all_eq_true.mp block1155Chunk41 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h42 : k < 517
  · exact List.all_eq_true.mp block1155Chunk42 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h43 : k < 529
  · exact List.all_eq_true.mp block1155Chunk43 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h44 : k < 541
  · exact List.all_eq_true.mp block1155Chunk44 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h45 : k < 553
  · exact List.all_eq_true.mp block1155Chunk45 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h46 : k < 565
  · exact List.all_eq_true.mp block1155Chunk46 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h47 : k < 577
  · exact List.all_eq_true.mp block1155Chunk47 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  exact List.all_eq_true.mp block1155Chunk48 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
end A359AllOrder
