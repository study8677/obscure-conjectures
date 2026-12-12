import GeometryMeanLink
import FourMissing
import SelfNegativeScale
import OddSemanticLink

namespace A401089.OddClassification
open Lean.Grind RationalCauchy ComplexPair SupportGeometry SupportFourier UnlabelledChords
open RootCharacterSum PolynomialFrobenius TreeReduction PentagonResidues FullPhaseAssembly GeometryResidueBridge
open SignedPairAssembly FourMissing SelfNegativeScale FixedRootTables OddSemanticLink GeometryMeanLink
attribute [local instance] Ring.intCast Semiring.natCast

theorem unweightedScale {A : Type} [CommRing A] (x : A) (b m n : Nat) (hN : n=b*m)
    (v u : Nat→Nat) (he : ∀ k,k<5 → v k=b*u k) :
    unweightedSum x n v=unweightedSum (x^b) m u := by
  unfold unweightedSum
  apply sumR_congr
  intro k hk
  rw [he k (List.mem_range.mp hk),pow_power,pow_power,hN,
    show 10*(b*m)=b*(10*m) by grind,Nat.mul_sub_left_distrib]

theorem odd_meanTerm_eq {A : Type} [CommRing A] (x : A) (D : Nat) (hx : x^(10*D)=1)
    (u : Nat→Nat) :
    sumR (meanTerms false D (u 0) (u 1) (u 2) (u 3) (u 4)) (fun j => x^j)=
      unweightedSum x D u := by
  let F (k : Nat) := x^((u k)%(10*D))+x^((10*D-u k)%(10*D))
  have h : sumR (meanTerms false D (u 0) (u 1) (u 2) (u 3) (u 4)) (fun j => x^j) =
      sumR (List.range 5) F := by
    unfold meanTerms pairedPowers
    change _=F 0+(F 1+(F 2+(F 3+(F 4+0))))
    unfold F rootOrder weight
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,
      Semiring.add_zero,List.nil_append,Nat.mul_zero,Nat.zero_add,sumR,Bool.false_eq_true,ite_false,List.foldr_cons,List.foldr_nil]
    change _=_
    grind
  rw [h]
  unfold unweightedSum
  apply sumR_congr
  intro k _
  unfold F
  rw [← root_exponent x (10*D) _ hx,← root_exponent x (10*D) _ hx]

theorem odd_selfnegative_classification {A : Type} [CommRing A] (x : A) (n : Nat) (hn : 0<n)
    (hOdd : n%2=1) (hx : IsExactRoot x (10*n))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (v : Nat→Nat) (he : ∀ k,k<5 → 0<v k ∧ v k<5*n)
    (hp : ∀ k,k<5 → v k%2=v 0%2)
    (hz : sumR (rawTerms n v) (fun j => x^j)=0)
    (hf : ∀ k,k<5 → let q := n/(n.gcd 3); v k%q=0 ∨ v k%q=q-v k%q) :
    (∀ k,k<5 → v k=v 0) ∨ unweightedSum x n v=0 := by
  let D := n.gcd 3
  let q := n/D
  let u := fun k => v k/q
  have hD : D=1 ∨ D=3 := gcd_prime_or_one n 3 prime_three
  have hN : n=q*D := (Nat.div_mul_cancel (Nat.gcd_dvd_left n 3)).symm
  have hqOdd : q%2=1 := by
    rcases hD with h | h <;> rw [hN,h] at hOdd <;> omega
  have hq : 0<q := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n 3)) (Nat.gcd_pos_of_pos_left 3 hn)
  have hd (k : Nat) (hk : k<5) : q∣v k := by
    have hh := hf k hk
    change v k%q=0 ∨ v k%q=q-v k%q at hh
    apply self_negative_odd_dvd q (v k) hq hqOdd
    rcases hh with h | h
    · rw [h,Nat.add_zero,Nat.zero_mod]
    · have hL := Nat.mod_lt (v k) hq
      rw [show v k%q+v k%q=q by omega,Nat.mod_self]
  obtain ⟨hX,hB,hSc⟩ := self_negative_scaling x q D n hq hN hx v hd he
  change ∀ k,k<5 → 0<u k ∧ u k<5*D at hB
  have hLift (k : Nat) (hk : k<5) : v k=q*u k := by
    rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel (hd k hk)).symm
  have hPar (k : Nat) (hk : k<5) : u k%2=v 0%2 := by
    have hP := hp k hk
    rw [hLift k hk,Nat.mul_mod,hqOdd,Nat.one_mul,Nat.mod_mod] at hP
    exact hP
  have hDom (k : Nat) (hk : k<5) : u k∈PentagonOdd.domain D (v 0%2) :=
    (PentagonOdd.inDomain _ _ _).mpr ⟨(hB k hk).1,(hB k hk).2,hPar k hk⟩
  have hRaw : sumR (rawTerms D u) (fun j => (x^q)^j)=0 := hSc.symm.trans hz
  have hFixed : rawTerms D u=fiveTerms false D (u 0) (u 1) (u 2) (u 3) (u 4) :=
    rawTerms_fixed false D u (fun k hk => by
      have h := (hB k hk).2
      change u k≤10*D
      omega)
  rw [hFixed] at hRaw
  rcases odd_root_fourier D (v 0%2) (u 0) (u 1) (u 2) (u 3) (u 4) hD
    (Nat.mod_lt _ (by decide)) (x^q) hX hInt dom (hDom 0 (by decide)) (hDom 1 (by decide))
    (hDom 2 (by decide)) (hDom 3 (by decide)) (hDom 4 (by decide)) hRaw with h | h
  · left
    intro k hk
    rw [hLift k hk,hLift 0 (by decide)]
    have hK : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
    rcases hK with rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [← h.1]
    · rw [← h.2.1]
    · rw [← h.2.2.1]
    · rw [← h.2.2.2]
  · right
    rw [unweightedScale x q D n hN v u hLift,← odd_meanTerm_eq (x^q) D hX.1 u]
    exact h


theorem plusExp_residue (n q k : Nat) (hDiv : q∣n) (e : Nat→Nat) :
    plusExp n e k%q=e k%q := by
  have h1 : q∣10*n := Nat.dvd_mul_left_of_dvd hDiv 10
  have h2 : q∣4*n*k := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd hDiv 4) k
  rw [plusExp,Nat.mod_mod_of_dvd _ h1,Nat.add_mod,Nat.mod_eq_zero_of_dvd h2,Nat.zero_add,Nat.mod_mod]

theorem odd_all_classification {A : Type} [CommRing A] (x : A) (n : Nat) (hn : 0<n)
    (hOdd : n%2=1) (hx : IsExactRoot x (10*n))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (v : Nat→Nat) (he : ∀ k,k<5 → 0<v k ∧ v k<5*n)
    (hp : ∀ k,k<5 → v k%2=v 0%2)
    (hz : sumR (rawTerms n v) (fun j => x^j)=0) :
    (∀ k,k<5 → v k=v 0) ∨ unweightedSum x n v=0 := by
  let D := n.gcd 3
  let q := n/D
  have hDiv : q∣n := ⟨D,(Nat.div_mul_cancel (Nat.gcd_dvd_left n 3)).symm⟩
  have hq : 0<q := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n 3)) (Nat.gcd_pos_of_pos_left 3 hn)
  have he' (k : Nat) (hk : k<5) : v k≤10*n := by have := (he k hk).2; omega
  by_cases hNon : ∃ k, k<5 ∧ 0<v k%q ∧ v k%q≠q-v k%q
  · obtain ⟨k,hk,hp',hnP⟩ := hNon
    let r := v k%q
    have hr : r<q := Nat.mod_lt _ hq
    have hA : active n q r v k=true :=
      (active_iff n q r v k).mpr (Or.inl (plusExp_residue n q k hDiv v))
    have hLen : 0<(actualPairs n q r v).length := by
      rw [← activeList_length]
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hk,hA⟩)
    have hP := geometric_exponents_signed_profile x n hn hx hInt dom v he' hz r hp' hr hnP
    change (actualPairs n q r v).length=0 ∨
      ((actualPairs n q r v).length=4 ∧ _) ∨ ((actualPairs n q r v).length=5 ∧ _) at hP
    rcases hP with hh | hh | hh
    · omega
    · obtain ⟨i,_,_,hE⟩ := four_missing_offset x n hn hx hInt dom v he hz r hp' hr hnP hh.1
      omega
    · exact all_full_constant_or_mean_zero x n hn hx hInt dom v he hz r hp' hr hnP hh.1
  · apply odd_selfnegative_classification x n hn hOdd hx hInt dom v he hp hz
    intro k hk
    by_cases he0 : v k%q=0
    · exact Or.inl he0
    · right
      apply Classical.byContradiction
      intro H
      exact hNon ⟨k,hk,by omega,H⟩

theorem odd_positive_offsets_constant (P : Int→Completion×Completion)
    (n : Nat) (hn : 0<n) (hOdd : n%2=1)
    (h0 : P 0=(1,0)) (hN : P (10*(n:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j : Int, 0<j → j<10*(n:Int) → 0<(P j).2)
    (hNon : ∀ j : Int, 0<j → j<20*(n:Int) → P j≠(1,0))
    (s : Int) (e : Int→Int)
    (hd : OffsetData P n (unitPhase5 P n (by omega) h0 hN ha hu hs) s e) :
    ∀ k : Nat, k<5 → e k=e 0 := by
  let x := geometricZ P
  let v (k : Nat) := (e k).toNat
  have he (j : Int) (_hj : 0≤j) (_hj' : j<5) : 0≤e j ∧ e j≤10*(n:Int) := by
    have h := hd.2.2.1 j
    omega
  have hv (k : Nat) (_hk : k<5) : 0<v k ∧ v k<5*n := by
    have h := hd.2.2.1 k
    change 0<(e (k:Int)).toNat ∧ (e (k:Int)).toNat<5*n
    omega
  have hvP (k : Nat) (_hk : k<5) : v k%2=v 0%2 := by
    have h1 := hd.2.2.1 (k:Int)
    have h2 := hd.2.2.1 0
    change (e (k:Int)).toNat%2=(e 0).toNat%2
    omega
  have hFour := raw_mode_exact P n hn h0 hN ha hu hs hNon e he
  have hZ : sumR (rawTerms n v) (fun j => x^j)=0 := by
    rw [hFour,hd.2.2.2.2.2.1,Semiring.mul_zero]
  have hi := PhasePolynomial.cauchy_complex_int_nonzero
  rcases odd_all_classification x n hn hOdd (geometricZ_exact P n hn h0 hN ha hNon)
    hi no_zero_divisors v hv hvP hZ with H | H
  · intro k hk
    have ha := (hd.2.2.1 (k:Int)).1
    have h0 := (hd.2.2.1 0).1
    have hh := H k hk
    change (e (k:Int)).toNat=(e 0).toNat at hh
    omega
  · exfalso
    rw [unweighted_eq_geometric_mean P n h0 hN ha hu e he] at H
    have ht : (2:C)≠0 := hi 2 (by decide)
    have hNull := (no_zero_divisors _ _ H).resolve_left ht
    have hRe := congrArg ComplexPair.re hNull
    change sum5 (fun j => (circleZ P (e j)).re)=0 at hRe
    have hPos := hd.2.2.2.2.1
    rw [hRe] at hPos
    grind

end A401089.OddClassification
