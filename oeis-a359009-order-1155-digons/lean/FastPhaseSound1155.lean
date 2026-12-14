import FastPhaseCheck00
import FastPhaseCheck01
import FastPhaseCheck02
import FastPhaseCheck03
import FastPhaseCheck04
import FastPhaseCheck05
import FastPhaseCheck06
import FastPhaseCheck07
import FastPhaseCheck08
import FastPhaseCheck09
import FastPhaseCheck10
import FastPhaseCheck11
import FastPhaseCheck12
import FastPhaseCheck13
import FastPhaseCheck14
import FastPhaseCheck15
import FastPhaseCheck16
import FastPhaseCheck17
import FastPhaseCheck18
import FastPhaseCheck19
import FastPhaseCheck20
import FastPhaseCheck21
import FastPhaseCheck22
import FastPhaseCheck23
import FastPhaseCheck24
import FastPhaseCheck25
import FastPhaseCheck26
import FastPhaseCheck27
import FastPhaseCheck28
import FastPhaseCheck29
import FastPhaseCheck30
import FastPhaseCheck31
import FastPhaseCheck32
import FastPhaseCheck33
import FastPhaseCheck34
import FastPhaseCheck35
import FastPhaseCheck36
namespace Recovery1155
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem fastPhase_pointwise (j : Nat) (h : j<1156) :
    fastPhase1155 j=cachedPhaseRaw j := by
  by_cases c0 : j<32
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass00 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c1 : j<64
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass01 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c2 : j<96
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass02 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c3 : j<128
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass03 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c4 : j<160
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass04 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c5 : j<192
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass05 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c6 : j<224
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass06 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c7 : j<256
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass07 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c8 : j<288
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass08 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c9 : j<320
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass09 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c10 : j<352
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass10 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c11 : j<384
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass11 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c12 : j<416
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass12 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c13 : j<448
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass13 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c14 : j<480
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass14 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c15 : j<512
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass15 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c16 : j<544
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass16 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c17 : j<576
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass17 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c18 : j<608
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass18 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c19 : j<640
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass19 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c20 : j<672
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass20 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c21 : j<704
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass21 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c22 : j<736
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass22 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c23 : j<768
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass23 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c24 : j<800
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass24 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c25 : j<832
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass25 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c26 : j<864
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass26 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c27 : j<896
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass27 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c28 : j<928
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass28 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c29 : j<960
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass29 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c30 : j<992
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass30 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c31 : j<1024
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass31 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c32 : j<1056
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass32 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c33 : j<1088
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass33 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c34 : j<1120
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass34 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  by_cases c35 : j<1152
  · apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass35 j _)
    exact List.mem_range'_1.mpr ⟨by omega,by omega⟩
  apply _root_.of_decide_eq_true (List.all_eq_true.mp fastPhasePass36 j _)
  exact List.mem_range'_1.mpr ⟨by omega,by omega⟩

theorem fast_phase_total (j : Nat) : fastPhase1155 j=cachedPhaseRaw j := by
  by_cases H : j<1156
  · exact fastPhase_pointwise j H
  · simp [fastPhase1155,H]

theorem fast_root_rows_eq (d : Nat) (row : List Cut) :
    fastRootRowOK d row=rootRowOK d row := by
  have e : fastPhase1155=cachedPhaseRaw := funext fast_phase_total
  simp only [fastRootRowOK,rootRowOK,fastRootCutOK,rootCutOK,e]

#print axioms fastPhase_pointwise
#print axioms fast_root_rows_eq
end Recovery1155
