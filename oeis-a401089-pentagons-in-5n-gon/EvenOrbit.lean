import EvenOrbitRows1
import EvenOrbitRows2
import EvenOrbitRows3
import EvenOrbitRows4
import EvenOrbitRows5

namespace PentagonEvenOrbit
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option pp.maxSteps 200

theorem domain_bounds {D i : Nat} (h : i ∈ domain D) : 0<i ∧ i<10*D := by
  obtain ⟨j,hj,he⟩ := List.mem_map.mp h
  have hh := List.mem_range.mp hj
  omega

theorem checked_every {D c : Nat} (hD : D=1 ∨ D=3) (hc : c ∈ domain D) :
    checked D c = true := by
  have h := domain_bounds hc
  rcases hD with rfl | rfl
  · have hs : c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact row20_1
    · exact row20_2
    · exact row20_3
    · exact row20_4
    · exact row20_5
    · exact row20_6
    · exact row20_7
    · exact row20_8
    · exact row20_9
  · have hs : c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 ∨ c=10 ∨ c=11 ∨ c=12 ∨ c=13 ∨ c=14 ∨ c=15 ∨ c=16 ∨ c=17 ∨ c=18 ∨ c=19 ∨ c=20 ∨ c=21 ∨ c=22 ∨ c=23 ∨ c=24 ∨ c=25 ∨ c=26 ∨ c=27 ∨ c=28 ∨ c=29 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact row60_1
    · exact row60_2
    · exact row60_3
    · exact row60_4
    · exact row60_5
    · exact row60_6
    · exact row60_7
    · exact row60_8
    · exact row60_9
    · exact row60_10
    · exact row60_11
    · exact row60_12
    · exact row60_13
    · exact row60_14
    · exact row60_15
    · exact row60_16
    · exact row60_17
    · exact row60_18
    · exact row60_19
    · exact row60_20
    · exact row60_21
    · exact row60_22
    · exact row60_23
    · exact row60_24
    · exact row60_25
    · exact row60_26
    · exact row60_27
    · exact row60_28
    · exact row60_29


theorem exceptional_membership {D a b c d e : Nat} (hD : D=1 ∨ D=3)
    (ha : a ∈ domain D) (hb : b ∈ domain D) (hc : c ∈ domain D)
    (hd : d ∈ domain D) (he : e ∈ domain D)
    (hf : four (vals D) a b c d e = 0) (hg : fourConj (vals D) a b c d e = 0)
    (hs : fourShift (vals D) a b c d e = 0) (ht : fourConjShift (vals D) a b c d e = 0)
    (hex : isExtra D (vals D) [a,b,c,d,e] = true) :
    [a,b,c,d,e] ∈ expected D := by
  have hcoll : collisionFree D = true := by
    rcases hD with rfl|rfl
    · exact collisionFree20
    · exact collisionFree60
  have keys := forced_keys (vals D) a b c d e hf hg hs ht
  have hFit : fits D c d = true ∧ fits D d e = true := by
    simp only [isExtra, contained, Bool.and_eq_true_iff] at hex
    grind
  have hr := recovered_complete hcoll ha hb hd he hFit.1 hFit.2 keys.1 keys.2
  exact (checked_consequence (checked_every hD hc)).2.1 _ hr hex

end PentagonEvenOrbit
