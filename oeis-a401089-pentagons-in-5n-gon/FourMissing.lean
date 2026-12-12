import SignedPairAssembly
import FixedRootTables

namespace A401089.FourMissing
open Lean.Grind SignedPairAssembly NonSelfResidues PentagonResidues
open PrimitivePolynomial PolynomialFrobenius RootCharacterSum TreeReduction
attribute [local instance] Ring.intCast Semiring.natCast

def active (n q r : Nat) (e : Nat→Nat) (k : Nat) : Bool :=
  (actualChoice n q r e k).isSome

def activeList (n q r : Nat) (e : Nat→Nat) : List Nat :=
  (List.range 5).filter (active n q r e)

def missingList (n q r : Nat) (e : Nat→Nat) : List Nat :=
  (List.range 5).filter (fun k => !(active n q r e k))

theorem active_iff (n q r : Nat) (e : Nat→Nat) (k : Nat) :
    active n q r e k=true ↔ plusExp n e k%q=r ∨ minusExp n e k%q=r := by
  unfold active actualChoice choosePair
  by_cases h1 : plusExp n e k%q=r <;> by_cases h2 : minusExp n e k%q=r <;> simp [h1,h2]

theorem activeList_length (n q r : Nat) (e : Nat→Nat) :
    (activeList n q r e).length=(actualPairs n q r e).length := by
  change ((List.range 5).filter (active n q r e)).length=((List.range 5).filterMap (actualChoice n q r e)).length
  rw [List.length_filterMap_eq_countP,List.countP_eq_length_filter]
  rfl

theorem filter_and_missing (p : Nat→Bool) (ks : List Nat) :
    (ks.filter p).length+(ks.filter (fun k => !(p k))).length=ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih => cases h : p k <;> simp [h] <;> omega

theorem four_missing_singleton (n q r : Nat) (e : Nat→Nat)
    (hFour : (actualPairs n q r e).length=4) :
    ∃ j, missingList n q r e=[j] := by
  have hl := filter_and_missing (active n q r e) (List.range 5)
  change (activeList n q r e).length+(missingList n q r e).length=(List.range 5).length at hl
  rw [activeList_length,hFour,List.length_range] at hl
  exact list_length_one_singleton _ (by omega)

theorem unshared_filters_bound (p q : Nat→Bool) (ks : List Nat)
    (hr : ∀ k∈ks, ¬(p k=true ∧ q k=true)) :
    (ks.filter p).length+(ks.filter q).length≤ks.length := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have h := ih (fun k hk => hr k (List.mem_cons_of_mem _ hk))
    have hk := hr k List.mem_cons_self
    cases h1 : p k <;> cases h2 : q k <;> simp [h1,h2] at * <;> omega

theorem both_eligible_only_partner (n q r s : Nat) (e : Nat→Nat) (k : Nat)
    (hq : 0<q) (hD : q∣n) (hr0 : 0<r) (hr : r<q) (hB : e k≤10*n)
    (hA : active n q r e k=true) (hB' : active n q s e k=true) :
    s=r ∨ s=q-r := by
  have ho := pair_opposite n q hD e k hB
  have ho' : (minusExp n e k+plusExp n e k)%q=0 := by rwa [Nat.add_comm]
  rcases (active_iff n q r e k).mp hA with h | h <;>
    rcases (active_iff n q s e k).mp hB' with H | H
  · exact Or.inl (H.symm.trans h)
  · exact Or.inr (H.symm.trans (residue_partner _ _ q r hq hr0 hr ho h))
  · exact Or.inr (H.symm.trans (residue_partner _ _ q r hq hr0 hr ho' h))
  · exact Or.inl (H.symm.trans h)

theorem four_missing_selfnegative {A : Type} [CommRing A] (x : A) (n : Nat) (hn : 0<n)
    (hx : IsExactRoot x (10*n)) (hInt : ∀ c : Int, c≠0 → (c:A)≠0)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) (e : Nat→Nat)
    (he : ∀ k, k<5 → e k≤10*n)
    (hz : sumR (rawTerms n e) (fun k => x^k)=0)
    (r j : Nat) (hr0 : 0<r) (hr : r<n/(n.gcd 3)) (_hne : r≠n/(n.gcd 3)-r)
    (hFour : (actualPairs n (n/(n.gcd 3)) r e).length=4)
    (hj : j<5) (hm : active n (n/(n.gcd 3)) r e j=false) :
    let q := n/(n.gcd 3)
    let s := plusExp n e j%q
    s=0 ∨ s=q-s := by
  let D := n.gcd 3
  let q := n/D
  let s := plusExp n e j%q
  change r<q at hr
  have hq : 0<q := by omega
  have hDiv : q∣n := ⟨D,(Nat.div_mul_cancel (Nat.gcd_dvd_left n 3)).symm⟩
  have hs : s<q := Nat.mod_lt _ hq
  change s=0 ∨ s=q-s
  by_cases hs0 : s=0
  · exact Or.inl hs0
  by_cases hsS : s=q-s
  · exact Or.inr hsS
  exfalso
  have hp : active n q s e j=true := (active_iff n q s e j).mpr (Or.inl rfl)
  have hS : s≠r ∧ s≠q-r := by
    constructor
    · intro h
      rw [h] at hp
      change active n q r e j=false at hm
      rw [hp] at hm
      contradiction
    · intro h
      have ho := pair_opposite n q hDiv e j (he j hj)
      have hm' : (plusExp n e j%q=r ↔ minusExp n e j%q=q-r) ∧
        (minusExp n e j%q=r ↔ plusExp n e j%q=q-r) :=
        residue_other_iff _ _ q r hq hr0 hr ho
      have hY := (active_iff n q r e j).mpr (Or.inr (hm'.2.mpr h))
      change active n q r e j=false at hm
      rw [hY] at hm
      contradiction
  have hDis : (activeList n q r e).length+(activeList n q s e).length≤5 := by
    have h := unshared_filters_bound (active n q r e) (active n q s e) (List.range 5)
      (fun k hk ⟨hK,hJ⟩ => by
        rcases both_eligible_only_partner n q r s e k hq hDiv hr0 hr
          (he k (List.mem_range.mp hk)) hK hJ with a | a
        · exact hS.1 a
        · exact hS.2 a)
    simpa [activeList] using h
  rw [activeList_length,activeList_length] at hDis
  have hAll := geometric_exponents_signed_profile x n hn hx hInt dom e he hz s (by omega) hs hsS
  have hPos : 0<(actualPairs n q s e).length := by
    rw [← activeList_length]
    apply List.length_pos_of_mem (a := j)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hj,hp⟩
  change (actualPairs n q r e).length=4 at hFour
  change (actualPairs n q s e).length=0 ∨
    ((actualPairs n q s e).length=4 ∧ _) ∨ ((actualPairs n q s e).length=5 ∧ _) at hAll
  rw [hFour] at hDis
  rcases hAll with h0 | h4 | h5 <;> omega


theorem residue_pair_sum_expand {A : Type} [CommRing A] (q s : Nat) (f : Nat→A)
    (P : Nat→Nat×Nat) (ks : List Nat) :
    sumR (residueTerms q s (pairedTerms (ks.map P))) f =
      sumR ks (fun k => (if (P k).1%q=s then f (P k).1 else 0)+
        (if (P k).2%q=s then f (P k).2 else 0)) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change sumR (residueTerms q s ([(P k).1,(P k).2]++pairedTerms (ks.map P))) f=_
    have hFilter (as bs : List Nat) : residueTerms q s (as++bs)=
        residueTerms q s as ++ residueTerms q s bs := List.filter_append as bs
    rw [hFilter,sumR_append,ih]
    change _=(_+_)+sumR ks _
    have hhead : sumR (residueTerms q s [(P k).1,(P k).2]) f =
        (if (P k).1%q=s then f (P k).1 else 0)+(if (P k).2%q=s then f (P k).2 else 0) := by
      by_cases h1 : (P k).1%q=s <;> by_cases h2 : (P k).2%q=s <;>
        simp [residueTerms,h1,h2,sumR] <;> grind
    rw [hhead]

theorem two_terms_antipodal {A : Type} [CommRing A] (x : A) (n k v : Nat) (hn : 0<n)
    (hx : IsExactRoot x (10*n)) (hv : 0<v ∧ v<5*n)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (h : x^((4*n*k+v)%(10*n))+x^((4*n*k+(10*n-v))%(10*n))=0) :
    2*v=5*n := by
  rw [← root_exponent x (10*n) _ hx.1,← root_exponent x (10*n) _ hx.1,
    Semiring.pow_add,Semiring.pow_add,← Semiring.left_distrib] at h
  have h0 : x^(4*n*k)*(x^v+x^(10*n-v))=x^(4*n*k)*0 := by
    rwa [Semiring.mul_zero]
  have hCancel := root_left_cancel x _ _ (10*n) (4*n*k) (by omega) hx.1 h0
  have hZ : x^(2*v)+1=0 := by
    have hC := congrArg (x^v*·) hCancel
    rw [Semiring.left_distrib,← Semiring.pow_add,← Semiring.pow_add,
      show v+v=2*v by omega,show v+(10*n-v)=10*n by omega,hx.1,Semiring.mul_zero] at hC
    exact hC
  have hHalf : x^(5*n)=(-1:A) := by
    have hN : 5*n*2=10*n := by omega
    exact FixedRootTables.half_root_neg x (5*n) (by omega) (hN.symm ▸ hx) dom
  exact exact_root_power_injective x (10*n) (2*v) (5*n) (by omega) hx
    (by omega) (by omega) (by rw [hHalf]; grind)

theorem four_missing_offset {A : Type} [CommRing A] (x : A) (n : Nat) (hn : 0<n)
    (hx : IsExactRoot x (10*n)) (hInt : ∀ c : Int, c≠0 → (c:A)≠0)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) (e : Nat→Nat)
    (he : ∀ k,k<5 → 0<e k ∧ e k<5*n)
    (hz : sumR (rawTerms n e) (fun k => x^k)=0)
    (r : Nat) (hr0 : 0<r) (hr : r<n/(n.gcd 3)) (hne : r≠n/(n.gcd 3)-r)
    (hFour : (actualPairs n (n/(n.gcd 3)) r e).length=4) :
    let q := n/(n.gcd 3)
    ∃ j, j<5 ∧ missingList n q r e=[j] ∧ 2*e j=5*n := by
  let D := n.gcd 3
  let q := n/D
  change r<q at hr
  change r≠q-r at hne
  have hq : 0<q := by omega
  have H : n=q*D := (Nat.div_mul_cancel (Nat.gcd_dvd_left n 3)).symm
  have hDiv : q∣n := ⟨D,H⟩
  have hM : q*(10*D)=10*n := by rw [H]; grind
  have hDP : 0<D := Nat.gcd_pos_of_pos_left 3 hn
  have he' (k : Nat) (hk : k<5) : e k≤10*n := by have := (he k hk).2; omega
  obtain ⟨j,hjL⟩ := four_missing_singleton n q r e hFour
  have hJ : j∈missingList n q r e := by rw [hjL]; simp
  have hjd := List.mem_filter.mp hJ
  have hj : j<5 := List.mem_range.mp hjd.1
  have hm : active n q r e j=false := by
    have h := hjd.2
    cases hk : active n q r e j <;> simp [hk] at h ⊢
  refine ⟨j,hj,hjL,?_⟩
  let s := plusExp n e j%q
  have hs : s<q := Nat.mod_lt _ hq
  have hSelf := four_missing_selfnegative x n hn hx hInt dom e he' hz r j hr0 hr hne hFour hj hm
  change s=0 ∨ s=q-s at hSelf
  have hMns : minusExp n e j%q=s := by
    have hB := pair_opposite n q hDiv e j (he' j hj)
    rcases hSelf with h0 | hS
    · rw [Nat.add_mod,show plusExp n e j%q=0 from h0,Nat.zero_add,Nat.mod_mod] at hB
      exact hB.trans h0.symm
    · have hP := residue_partner (plusExp n e j) (minusExp n e j) q s hq (by omega) hs hB rfl
      exact hP.trans hS.symm
  have hsep : s≠r ∧ s≠q-r := by
    constructor <;> intro h0
    · exact Bool.noConfusion ((active_iff n q r e j).mpr (Or.inl h0) |>.symm.trans hm)
    · rcases hSelf with h | h
      · omega
      · omega
  have hNo (k : Nat) (hk : k<5) (hkJ : k≠j) : plusExp n e k%q≠s ∧ minusExp n e k%q≠s := by
    have hrA : active n q r e k=true := by
      cases ht : active n q r e k
      · have a : k∈missingList n q r e := List.mem_filter.mpr ⟨List.mem_range.mpr hk,by simp [ht]⟩
        rw [hjL,List.mem_singleton] at a
        exact False.elim (hkJ a)
      · rfl
    have hrB : active n q s e k≠true := by
      intro hB
      exact (both_eligible_only_partner n q r s e k hq hDiv hr0 hr (he' k hk) hrA hB).elim hsep.1 hsep.2
    exact ⟨fun h => hrB ((active_iff n q s e k).mpr (Or.inl h)),
      fun h => hrB ((active_iff n q s e k).mpr (Or.inr h))⟩
  obtain ⟨_,hV⟩ := pentagon_residue_split x n hn hx hInt dom e he' hz
  have hBounds (k : Nat) (hk : k∈rawTerms n e) : k<q*(10*D) := by
    rw [hM]
    exact rawTerms_bound n hn e k hk
  have hOne : (1:A)≠0 := by simpa only [Ring.intCast_one] using hInt 1 (by decide)
  have hGroup := (residue_power_sum_iff_normalized x q (10*D) s hq (by omega) hs
    (hM.symm ▸ hx.1) hOne dom (rawTerms n e) hBounds).mpr (hV s hs)
  unfold rawTerms at hGroup
  rw [residue_pair_sum_expand] at hGroup
  have hId (k : Nat) (hk : k∈List.range 5) :
      (if plusExp n e k%q=s then x^(plusExp n e k) else 0)+
        (if minusExp n e k%q=s then x^(minusExp n e k) else 0)=
        if k=j then x^(plusExp n e j)+x^(minusExp n e j) else 0 := by
    by_cases eq : k=j
    · subst k
      rw [ite_eq_left hMns,ite_eq_left (show j=j from rfl),ite_eq_left (show plusExp n e j%q=s from rfl)]
    · have h := hNo k (List.mem_range.mp hk) eq
      rw [ite_eq_right eq,ite_eq_right h.1,ite_eq_right h.2]
      grind
  rw [sumR_congr _ _ _ hId,sumR_one_key _ List.nodup_range j (List.mem_range.mpr hj)] at hGroup
  exact two_terms_antipodal x n j (e j) hn hx (he j hj) dom hGroup

end A401089.FourMissing
