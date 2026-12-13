import OddPolygonCheckedSmallOrders
import CanonicalOrder5
import CanonicalOrder7
import CanonicalOrder9
import CanonicalOrder11
import CanonicalOrder13
import CanonicalOrder15
import CanonicalOrder17
import CanonicalOrder19
import CanonicalOrder21
import CanonicalOrder23
import CanonicalOrder25
import CanonicalOrder27
import ReducedOrder29
import ReducedOrder31
import ReducedOrder33
import ReducedOrder35
import ReducedOrder37
import ReducedOrder39
import ReducedOrder41
import ReducedOrder43
import ReducedOrder45
import ReducedOrder47
import ReducedOrder49
import ReducedOrder51
import ReducedOrder53
import ReducedOrder55
import ReducedOrder57
import ReducedOrder59
import ReducedOrder61
import ReducedOrder63
import ReducedOrder65
import ReducedOrder67
import ReducedOrder69

namespace A359009.OddPolygonLowerThrough69
open Lean.Grind Std A401089 RationalCauchy ComplexPair OrderedRing OrderedCircle SupportFourier
open OddPolygonCandidate OddPolygonLiteralExclusion OddPolygonCheckedSmallOrders
open CapSharedExclude (half)

theorem check5 : KernelCensus 5 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 5).2=0 := congrArg Prod.snd H
  exact CanonicalOrder5.all_canonical Q O A (U 1) Z S a b c I J K L

theorem check7 : KernelCensus 7 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 7).2=0 := congrArg Prod.snd H
  exact CanonicalOrder7.all_canonical Q O A (U 1) Z S a b c I J K L

theorem check9 : KernelCensus 9 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 9).2=0 := congrArg Prod.snd H
  exact CanonicalOrder9.all_canonical Q O A (U 1) Z S a b c I J K L

theorem check11 : KernelCensus 11 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 11).2=0 := congrArg Prod.snd H
  exact CanonicalOrder11.all_canonical Q O A (U 1) Z S a b c I J K L

theorem check13 : KernelCensus 13 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 13).2=0 := congrArg Prod.snd H
  exact CanonicalOrder13.all_canonical Q O A (U 1) Z S a b c I J K L

theorem check15 : KernelCensus 15 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 15).2=0 := congrArg Prod.snd H
  exact CanonicalOrder15.all_canonical Q O A (U 1) Z S a b c I J K L

theorem check17 : KernelCensus 17 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 17).2=0 := congrArg Prod.snd H
  exact CanonicalOrder17.all_canonical Q O A (U 1) Z S a b c I J K L

theorem check19 : KernelCensus 19 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 19).2=0 := congrArg Prod.snd H
  exact CanonicalOrder19.all_canonical Q O A (U 1) Z S a b c I J K L

theorem check21 : KernelCensus 21 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 21).2=0 := congrArg Prod.snd H
  exact CanonicalOrder21.all_canonical Q O A (U 1) Z S a b c I J K L

theorem check23 : KernelCensus 23 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 23).2=0 := congrArg Prod.snd H
  exact CanonicalOrder23.all_canonical Q O A (U 1) Z S a b c I J K L

theorem check25 : KernelCensus 25 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 25).2=0 := congrArg Prod.snd H
  exact CanonicalOrder25.all_canonical Q O A (U 1) Z S a b c I J K L

theorem check27 : KernelCensus 27 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 27).2=0 := congrArg Prod.snd H
  exact CanonicalOrder27.all_canonical Q O A (U 1) Z S a b c I J K L

theorem check29 : KernelCensus 29 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 29).2=0 := congrArg Prod.snd H
  exact ReducedOrder29.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check31 : KernelCensus 31 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 31).2=0 := congrArg Prod.snd H
  exact ReducedOrder31.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check33 : KernelCensus 33 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 33).2=0 := congrArg Prod.snd H
  exact ReducedOrder33.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check35 : KernelCensus 35 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 35).2=0 := congrArg Prod.snd H
  exact ReducedOrder35.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check37 : KernelCensus 37 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 37).2=0 := congrArg Prod.snd H
  exact ReducedOrder37.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check39 : KernelCensus 39 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 39).2=0 := congrArg Prod.snd H
  exact ReducedOrder39.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check41 : KernelCensus 41 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 41).2=0 := congrArg Prod.snd H
  exact ReducedOrder41.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check43 : KernelCensus 43 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 43).2=0 := congrArg Prod.snd H
  exact ReducedOrder43.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check45 : KernelCensus 45 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 45).2=0 := congrArg Prod.snd H
  exact ReducedOrder45.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check47 : KernelCensus 47 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 47).2=0 := congrArg Prod.snd H
  exact ReducedOrder47.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check49 : KernelCensus 49 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 49).2=0 := congrArg Prod.snd H
  exact ReducedOrder49.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check51 : KernelCensus 51 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 51).2=0 := congrArg Prod.snd H
  exact ReducedOrder51.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check53 : KernelCensus 53 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 53).2=0 := congrArg Prod.snd H
  exact ReducedOrder53.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check55 : KernelCensus 55 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 55).2=0 := congrArg Prod.snd H
  exact ReducedOrder55.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check57 : KernelCensus 57 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 57).2=0 := congrArg Prod.snd H
  exact ReducedOrder57.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check59 : KernelCensus 59 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 59).2=0 := congrArg Prod.snd H
  exact ReducedOrder59.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check61 : KernelCensus 61 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 61).2=0 := congrArg Prod.snd H
  exact ReducedOrder61.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check63 : KernelCensus 63 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 63).2=0 := congrArg Prod.snd H
  exact ReducedOrder63.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check65 : KernelCensus 65 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 65).2=0 := congrArg Prod.snd H
  exact ReducedOrder65.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check67 : KernelCensus 67 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 67).2=0 := congrArg Prod.snd H
  exact ReducedOrder67.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem check69 : KernelCensus 69 := by
  intro Q O A U H S a b c I J K L M N
  have Z : (Q 69).2=0 := congrArg Prod.snd H
  exact ReducedOrder69.all_reduced Q O A (U 1) Z S a b c I J K L M N

theorem complete (n : Nat) (L : 3≤n) (U : n≤69) (O : n%2=1) : KernelCensus n := by
  by_cases H : n=3
  · subst n
    exact check3
  by_cases H5 : n=5
  · subst n
    exact check5
  by_cases H7 : n=7
  · subst n
    exact check7
  by_cases H9 : n=9
  · subst n
    exact check9
  by_cases H11 : n=11
  · subst n
    exact check11
  by_cases H13 : n=13
  · subst n
    exact check13
  by_cases H15 : n=15
  · subst n
    exact check15
  by_cases H17 : n=17
  · subst n
    exact check17
  by_cases H19 : n=19
  · subst n
    exact check19
  by_cases H21 : n=21
  · subst n
    exact check21
  by_cases H23 : n=23
  · subst n
    exact check23
  by_cases H25 : n=25
  · subst n
    exact check25
  by_cases H27 : n=27
  · subst n
    exact check27
  by_cases H29 : n=29
  · subst n
    exact check29
  by_cases H31 : n=31
  · subst n
    exact check31
  by_cases H33 : n=33
  · subst n
    exact check33
  by_cases H35 : n=35
  · subst n
    exact check35
  by_cases H37 : n=37
  · subst n
    exact check37
  by_cases H39 : n=39
  · subst n
    exact check39
  by_cases H41 : n=41
  · subst n
    exact check41
  by_cases H43 : n=43
  · subst n
    exact check43
  by_cases H45 : n=45
  · subst n
    exact check45
  by_cases H47 : n=47
  · subst n
    exact check47
  by_cases H49 : n=49
  · subst n
    exact check49
  by_cases H51 : n=51
  · subst n
    exact check51
  by_cases H53 : n=53
  · subst n
    exact check53
  by_cases H55 : n=55
  · subst n
    exact check55
  by_cases H57 : n=57
  · subst n
    exact check57
  by_cases H59 : n=59
  · subst n
    exact check59
  by_cases H61 : n=61
  · subst n
    exact check61
  by_cases H63 : n=63
  · subst n
    exact check63
  by_cases H65 : n=65
  · subst n
    exact check65
  by_cases H67 : n=67
  · subst n
    exact check67
  by_cases H69 : n=69
  · subst n
    exact check69
  omega

theorem no_literal_digons_through_69 (i : Nat) (L : 3≤i) (U : i≤69) (O : i%2=1) :
    HasNoDigon i := ordered_phase_no_literal_digon i L O (complete i L U O)

end A359009.OddPolygonLowerThrough69
