import IncidentPowerSigns
import Order281Root

namespace GeneralOddShell.Order281
open Lean.Grind Lean.Grind.OrderedRing IntCap AwgnCompletion A359Topology A359AllOrder Recovery1155
local notation "R" => RatCompletion
attribute [local instance] Ring.intCast
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def pair : ResidualPair 281 := ⟨0,9,24,142⟩
def outside : ThirdRow 281 := ⟨pair,2,220⟩

def endpoint (x : Fin 281) : Prop := x=0 ∨ x=9 ∨ x=24 ∨ x=142

abbrev omitted (x y : Fin 281) :=
  x=y ∨ (x=0∧y=9) ∨ (x=9∧y=0) ∨ (x=24∧y=142) ∨ (x=142∧y=24)

def checkOne (x : Fin 281) (j : Nat) : Bool :=
  if h : j < 281 then
    if omitted x ⟨j,h⟩ then true
    else decide (0<((ThirdRow.mk pair x ⟨j,h⟩).box base.vertexBoxes).lo)
  else false

def allFour (j : Nat) : Bool :=
  checkOne 0 j && checkOne 9 j && checkOne 24 j && checkOne 142 j

theorem outsideOK : (outside.box base.vertexBoxes).hi < 0 := by decide +kernel
theorem crossingOK : 0 < (pair.discBox base.vertexBoxes).lo := by decide +kernel

theorem check0 : (List.range' 0 12).all allFour = true := by decide +kernel
theorem check12 : (List.range' 12 12).all allFour = true := by decide +kernel
theorem check24 : (List.range' 24 12).all allFour = true := by decide +kernel
theorem check36 : (List.range' 36 12).all allFour = true := by decide +kernel
theorem check48 : (List.range' 48 12).all allFour = true := by decide +kernel
theorem check60 : (List.range' 60 12).all allFour = true := by decide +kernel
theorem check72 : (List.range' 72 12).all allFour = true := by decide +kernel
theorem check84 : (List.range' 84 12).all allFour = true := by decide +kernel
theorem check96 : (List.range' 96 12).all allFour = true := by decide +kernel
theorem check108 : (List.range' 108 12).all allFour = true := by decide +kernel
theorem check120 : (List.range' 120 12).all allFour = true := by decide +kernel
theorem check132 : (List.range' 132 12).all allFour = true := by decide +kernel
theorem check144 : (List.range' 144 12).all allFour = true := by decide +kernel
theorem check156 : (List.range' 156 12).all allFour = true := by decide +kernel
theorem check168 : (List.range' 168 12).all allFour = true := by decide +kernel
theorem check180 : (List.range' 180 12).all allFour = true := by decide +kernel
theorem check192 : (List.range' 192 12).all allFour = true := by decide +kernel
theorem check204 : (List.range' 204 12).all allFour = true := by decide +kernel
theorem check216 : (List.range' 216 12).all allFour = true := by decide +kernel
theorem check228 : (List.range' 228 12).all allFour = true := by decide +kernel
theorem check240 : (List.range' 240 12).all allFour = true := by decide +kernel
theorem check252 : (List.range' 252 12).all allFour = true := by decide +kernel
theorem check264 : (List.range' 264 12).all allFour = true := by decide +kernel
theorem check276 : (List.range' 276 5).all allFour = true := by decide +kernel

theorem allFour_at (j : Nat) (hj : j < 281) : allFour j = true := by
  by_cases h0 : j < 12
  · exact List.all_eq_true.mp check0 j (List.mem_range'.mpr ⟨j-0,by omega,by omega⟩)
  by_cases h12 : j < 24
  · exact List.all_eq_true.mp check12 j (List.mem_range'.mpr ⟨j-12,by omega,by omega⟩)
  by_cases h24 : j < 36
  · exact List.all_eq_true.mp check24 j (List.mem_range'.mpr ⟨j-24,by omega,by omega⟩)
  by_cases h36 : j < 48
  · exact List.all_eq_true.mp check36 j (List.mem_range'.mpr ⟨j-36,by omega,by omega⟩)
  by_cases h48 : j < 60
  · exact List.all_eq_true.mp check48 j (List.mem_range'.mpr ⟨j-48,by omega,by omega⟩)
  by_cases h60 : j < 72
  · exact List.all_eq_true.mp check60 j (List.mem_range'.mpr ⟨j-60,by omega,by omega⟩)
  by_cases h72 : j < 84
  · exact List.all_eq_true.mp check72 j (List.mem_range'.mpr ⟨j-72,by omega,by omega⟩)
  by_cases h84 : j < 96
  · exact List.all_eq_true.mp check84 j (List.mem_range'.mpr ⟨j-84,by omega,by omega⟩)
  by_cases h96 : j < 108
  · exact List.all_eq_true.mp check96 j (List.mem_range'.mpr ⟨j-96,by omega,by omega⟩)
  by_cases h108 : j < 120
  · exact List.all_eq_true.mp check108 j (List.mem_range'.mpr ⟨j-108,by omega,by omega⟩)
  by_cases h120 : j < 132
  · exact List.all_eq_true.mp check120 j (List.mem_range'.mpr ⟨j-120,by omega,by omega⟩)
  by_cases h132 : j < 144
  · exact List.all_eq_true.mp check132 j (List.mem_range'.mpr ⟨j-132,by omega,by omega⟩)
  by_cases h144 : j < 156
  · exact List.all_eq_true.mp check144 j (List.mem_range'.mpr ⟨j-144,by omega,by omega⟩)
  by_cases h156 : j < 168
  · exact List.all_eq_true.mp check156 j (List.mem_range'.mpr ⟨j-156,by omega,by omega⟩)
  by_cases h168 : j < 180
  · exact List.all_eq_true.mp check168 j (List.mem_range'.mpr ⟨j-168,by omega,by omega⟩)
  by_cases h180 : j < 192
  · exact List.all_eq_true.mp check180 j (List.mem_range'.mpr ⟨j-180,by omega,by omega⟩)
  by_cases h192 : j < 204
  · exact List.all_eq_true.mp check192 j (List.mem_range'.mpr ⟨j-192,by omega,by omega⟩)
  by_cases h204 : j < 216
  · exact List.all_eq_true.mp check204 j (List.mem_range'.mpr ⟨j-204,by omega,by omega⟩)
  by_cases h216 : j < 228
  · exact List.all_eq_true.mp check216 j (List.mem_range'.mpr ⟨j-216,by omega,by omega⟩)
  by_cases h228 : j < 240
  · exact List.all_eq_true.mp check228 j (List.mem_range'.mpr ⟨j-228,by omega,by omega⟩)
  by_cases h240 : j < 252
  · exact List.all_eq_true.mp check240 j (List.mem_range'.mpr ⟨j-240,by omega,by omega⟩)
  by_cases h252 : j < 264
  · exact List.all_eq_true.mp check252 j (List.mem_range'.mpr ⟨j-252,by omega,by omega⟩)
  by_cases h264 : j < 276
  · exact List.all_eq_true.mp check264 j (List.mem_range'.mpr ⟨j-264,by omega,by omega⟩)
  exact List.all_eq_true.mp check276 j (List.mem_range'.mpr ⟨j-276,by omega,by omega⟩)

theorem incident_interval_positive (x y : Fin 281) (hx : endpoint x) (hne : ¬omitted x y) :
    0<((ThirdRow.mk pair x y).box base.vertexBoxes).lo := by
  have H := allFour_at y.val y.isLt
  simp only [allFour, Bool.and_eq_true] at H
  have ht : checkOne x y.val = true := by
    rcases hx with rfl | rfl | rfl | rfl
    · exact H.1.1.1
    · exact H.1.1.2
    · exact H.1.2
    · exact H.2
  have hj : y.val < 281 := y.isLt
  have eq : (⟨y.val,hj⟩ : Fin 281)=y := by cases y; rfl
  simpa only [checkOne, dite_eq_left hj, eq, ite_eq_right hne, decide_eq_true_eq] using ht

theorem shared_endpoint_is_not_enough :
    ∃ P : Polygon 281,
      let A := P.chord 0 9 (by decide)
      let B := P.chord 24 142 (by decide)
      let W := P.chord 2 220 (by decide)
      0 < circleDisc A B ∧
      ThirdValue1155 (B.center.sub A.center) (W.center.sub A.center) A.rsq B.rsq W.rsq < 0 ∧
      ∀ x y : Fin 281, endpoint x → ¬omitted x y → ∀ hxy : x≠y,
        let C := P.chord x y hxy
        0 < ThirdValue1155 (B.center.sub A.center) (C.center.sub A.center) A.rsq B.rsq C.rsq := by
  obtain ⟨P, H⟩ := base.polygon
  refine ⟨P, ?_, ?_, ?_⟩
  · exact generic_disc_box_pos P base.S base.vertexBoxes H pair (by decide) (by decide) crossingOK
  · exact generic_real_third_box P base.S base.sp base.vertexBoxes H outside
      (by decide) (by decide) (by decide) outsideOK
  · intro x y he ho hxy
    exact generic_real_third_box_pos P base.S base.sp base.vertexBoxes H ⟨pair,x,y⟩
      (show (0 : Fin 281) ≠ 9 from by decide) (show (24 : Fin 281) ≠ 142 from by decide) hxy (incident_interval_positive x y he ho)

#print axioms shared_endpoint_is_not_enough

end GeneralOddShell.Order281
