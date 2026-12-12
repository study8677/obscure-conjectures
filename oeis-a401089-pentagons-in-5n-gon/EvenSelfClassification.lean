import OddClassification

namespace A401089.EvenSelfClassification
open Lean.Grind PolynomialFrobenius RootCharacterSum PentagonResidues OddClassification SelfNegativeScale
open FixedRootTables FullPhaseAssembly EvenSemanticLink
attribute [local instance] Ring.intCast Semiring.natCast

def natFits (n a b : Nat) : Prop :=
  a≤b+2*n ∧ b≤a+2*n ∧ 2*n≤a+b ∧ a+b≤8*n

def fiveOffsets (u : Nat → Nat) : List Nat := [u 0,u 1,u 2,u 3,u 4]

theorem scale_fit (n b D a c : Nat) (hb : 0<b) (hN : n=b*(2*D)) :
    natFits n (b*a) (b*c) → PentagonEvenOrbit.fits D a c=true := by
  intro h
  unfold natFits at h
  rw [hN] at h
  have hp (k : Nat) : k*(b*(2*D))=b*(k*(2*D)) := by grind
  simp only [hp 2,hp 8,← Nat.mul_add] at h
  have h1 := (Nat.le_of_mul_le_mul_left h.1 hb)
  have h2 := (Nat.le_of_mul_le_mul_left h.2.1 hb)
  have h3 := (Nat.le_of_mul_le_mul_left h.2.2.1 hb)
  have h4 := (Nat.le_of_mul_le_mul_left h.2.2.2 hb)
  simp only [PentagonEvenOrbit.fits,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega⟩

theorem even_meanSum_eq {A : Type} [CommRing A] (x : A) (D : Nat) (hx : x^(20*D)=1)
    (u : Nat→Nat) (h : ∀ k,k<5 → u k≤20*D) :
    evenSum D x [(0,u 0),(0,u 1),(0,u 2),(0,u 3),(0,u 4)]=unweightedSum x (2*D) u := by
  rw [evenSum_cons _ _ hx 0 _ (h 0 (by decide)),evenSum_cons _ _ hx 0 _ (h 1 (by decide)),
    evenSum_cons _ _ hx 0 _ (h 2 (by decide)),evenSum_cons _ _ hx 0 _ (h 3 (by decide)),
    evenSum_cons _ _ hx 0 _ (h 4 (by decide))]
  have hW : 10*(2*D)=20*D := by omega
  unfold harmonic unweightedSum
  rw [hW]
  simp only [Semiring.pow_zero,Semiring.one_mul]
  rfl

theorem even_selfnegative_classification {A : Type} [CommRing A] (x : A) (n : Nat) (hn : 0<n)
    (hE : n%2=0) (hx : IsExactRoot x (10*n))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (v : Nat→Nat) (he : ∀ k,k<5 → 0<v k ∧ v k<5*n)
    (hf : ∀ k,k<5 → let q := n/(n.gcd 3); v k%q=0 ∨ v k%q=q-v k%q)
    (hFit : ∀ k,k<5 → natFits n (v k) (v ((k+1)%5)))
    (hz : sumR (rawTerms n v) (fun j => x^j)=0)
    (hmean : unweightedSum x n v≠0) :
    let D := n.gcd 3
    let b := (n/D)/2
    let u := fun k => v k/b
    (∀ k,k<5 → v k=b*u k) ∧
      ((∀ k,k<5 → v k=v 0) ∨ fiveOffsets u∈PentagonEvenOrbit.generic D ∨
        fiveOffsets u∈PentagonEvenOrbit.expected D) := by
  let D := n.gcd 3
  let q := n/D
  let b := q/2
  let u := fun k => v k/b
  have hD : D=1 ∨ D=3 := gcd_prime_or_one n 3 prime_three
  have hq : 0<q := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n 3)) (Nat.gcd_pos_of_pos_left 3 hn)
  have hN : n=q*D := (Nat.div_mul_cancel (Nat.gcd_dvd_left n 3)).symm
  have hQ : q%2=0 := by
    rcases hD with H | H <;> rw [hN,H] at hE <;> omega
  have hQ' : q=2*b := by
    exact (Nat.mod_add_div q 2).symm.trans (by rw [hQ,Nat.zero_add])
  have hb : 0<b := by omega
  have hnB : n=b*(2*D) := by rw [hN,hQ']; grind
  have hd (k : Nat) (hk : k<5) : b∣v k := by
    have H := hf k hk
    change v k%q=0 ∨ v k%q=q-v k%q at H
    apply self_negative_even_dvd b (v k) hb
    rw [← hQ']
    rcases H with H | H
    · rw [H,Nat.add_zero,Nat.zero_mod]
    · have hL := Nat.mod_lt (v k) hq
      rw [show v k%q+v k%q=q by omega,Nat.mod_self]
  have hL (k : Nat) (hk : k<5) : v k=b*u k := by
    rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel (hd k hk)).symm
  refine ⟨hL,?_⟩
  by_cases hc : ∀ k,k<5 → v k=v 0
  · exact Or.inl hc
  right
  by_cases hG : fiveOffsets u∈PentagonEvenOrbit.generic D
  · exact Or.inl hG
  right
  obtain ⟨hX,hB,hScale⟩ := self_negative_scaling x b (2*D) n hb hnB hx v hd he
  change ∀ k,k<5 → 0<u k ∧ u k<5*(2*D) at hB
  have hR : 10*(2*D)=20*D := by omega
  rw [hR] at hX
  have hFront (k : Nat) (hk : k<5) : u k∈PentagonEvenOrbit.domain D := by
    have H := hB k hk
    refine List.mem_map.mpr ⟨u k-1,List.mem_range.mpr (by omega),by omega⟩
  have hF : evenSum D (x^b) [(0,u 0),(1,u 1),(2,u 2),(3,u 3),(4,u 4)]=0 := by
    have hZ := hScale.symm.trans hz
    change sumR (rawTerms (2*D) u) (fun j => (x^b)^j)=0 at hZ
    have eq : rawTerms (2*D) u =
        ([(0,u 0),(1,u 1),(2,u 2),(3,u 3),(4,u 4)] : List (Nat×Nat)).flatMap (pairedPowers true D) :=
      rawTerms_fixed true D u (fun k hk => by have := (hB k hk).2; change u k≤20*D; omega)
    rw [eq] at hZ
    exact hZ
  have hMean : evenSum D (x^b) [(0,u 0),(0,u 1),(0,u 2),(0,u 3),(0,u 4)]≠0 := by
    rw [even_meanSum_eq (x^b) D hX.1 u (fun k hk => by have := (hB k hk).2; omega),
      ← unweightedScale x b (2*D) n hnB v u hL]
    exact hmean
  have hGeo (k : Nat) (hk : k<5) : PentagonEvenOrbit.fits D (u k) (u ((k+1)%5))=true := by
    have H := hFit k hk
    rw [hL _ hk,hL _ (Nat.mod_lt _ (by decide))] at H
    exact scale_fit n b D _ _ hb hnB H
  have hNC : ¬(u 0=u 1 ∧ u 0=u 2 ∧ u 0=u 3 ∧ u 0=u 4) := by
    intro h
    apply hc
    intro k hk
    rw [hL _ hk,hL _ (by decide)]
    have hcase : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [← h.1]
    · rw [← h.2.1]
    · rw [← h.2.2.1]
    · rw [← h.2.2.2]
  have hGeo' : PentagonEvenOrbit.contained D (u 0) (u 1) (u 2) (u 3) (u 4)=true := by
    unfold PentagonEvenOrbit.contained
    have g0 : PentagonEvenOrbit.fits D (u 0) (u 1)=true := hGeo 0 (by decide)
    have g1 : PentagonEvenOrbit.fits D (u 1) (u 2)=true := hGeo 1 (by decide)
    have g2 : PentagonEvenOrbit.fits D (u 2) (u 3)=true := hGeo 2 (by decide)
    have g3 : PentagonEvenOrbit.fits D (u 3) (u 4)=true := hGeo 3 (by decide)
    have g4 : PentagonEvenOrbit.fits D (u 4) (u 0)=true := hGeo 4 (by decide)
    rw [g0,g1,g2,g3,g4]; rfl
  exact even_orbit_root_link D _ _ _ _ _ hD (x^b) hX hInt dom
    (hFront 0 (by decide)) (hFront 1 (by decide)) (hFront 2 (by decide)) (hFront 3 (by decide))
    (hFront 4 (by decide)) hF hMean hGeo' hNC hG


open RationalCauchy ComplexPair SupportGeometry SupportFourier UnlabelledChords GeometryResidueBridge
open GeometryMeanLink SignedPairAssembly FourMissing

theorem positive_even_candidate_types (P : Int→Completion×Completion)
    (n : Nat) (hn : 0<n) (hEven : n%2=0)
    (h0 : P 0=(1,0)) (hN : P (10*(n:Int))=(-1,0))
    (ha : ∀ a b, P (a+b)=OrderedCircle.cmul (P a) (P b))
    (hu : ∀ a, OrderedCircle.normSq (P a).1 (P a).2=1)
    (hs : ∀ j, 0<j → j<10*(n:Int) → 0<(P j).2)
    (hNon : ∀ j : Int, 0<j → j<20*(n:Int) → P j≠(1,0))
    (s : Int) (e : Int→Int)
    (hd : OffsetData P n (unitPhase5 P n (by omega) h0 hN ha hu hs) s e) :
    let D := n.gcd 3
    let q := n/D
    let b := q/2
    let v := fun k : Nat => (e k).toNat
    let u := fun k => v k/b
    (∀ k : Nat,k<5 → e k=e 0) ∨
      (∃ r, 0<r ∧ r<q ∧ r≠q-r ∧ (actualPairs n q r v).length=4 ∧
        ∃ j,j<5 ∧ missingList n q r v=[j] ∧ 2*v j=5*n) ∨
      ((∀ k,k<5 → v k=b*u k) ∧
        (fiveOffsets u∈PentagonEvenOrbit.generic D ∨ fiveOffsets u∈PentagonEvenOrbit.expected D)) := by
  let x := geometricZ P
  let v (k : Nat) := (e k).toNat
  let D := n.gcd 3
  let q := n/D
  have he (j : Int) (_hj : 0≤j) (_hj' : j<5) : 0≤e j ∧ e j≤10*(n:Int) := by
    have h := hd.2.2.1 j
    omega
  have hv (k : Nat) (_hk : k<5) : 0<v k ∧ v k<5*n := by
    have h := hd.2.2.1 k
    change 0<(e (k:Int)).toNat ∧ (e (k:Int)).toNat<5*n
    omega
  have hB (k : Nat) (hk : k<5) : v k≤10*n := by have := (hv k hk).2; omega
  have hFour := raw_mode_exact P n hn h0 hN ha hu hs hNon e he
  have hZ : sumR (rawTerms n v) (fun j => x^j)=0 := by
    rw [hFour,hd.2.2.2.2.2.1,Semiring.mul_zero]
  have hi := PhasePolynomial.cauchy_complex_int_nonzero
  have hx := geometricZ_exact P n hn h0 hN ha hNon
  have hMean : unweightedSum x n v≠0 := by
    intro h
    rw [unweighted_eq_geometric_mean P n h0 hN ha hu e he] at h
    have H := (no_zero_divisors _ _ h).resolve_left (show (2:C)≠0 from hi 2 (by decide))
    have hRe := congrArg ComplexPair.re H
    change sum5 (fun j => (circleZ P (e j)).re)=0 at hRe
    have hPos := hd.2.2.2.2.1
    rw [hRe] at hPos
    grind
  have hDiv : q∣n := ⟨D,(Nat.div_mul_cancel (Nat.gcd_dvd_left n 3)).symm⟩
  have hq : 0<q := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n 3)) (Nat.gcd_pos_of_pos_left 3 hn)
  by_cases hS : ∃ k,k<5 ∧ 0<v k%q ∧ v k%q≠q-v k%q
  · obtain ⟨k,hk,hp,hnP⟩ := hS
    let r := v k%q
    have hr : r<q := Nat.mod_lt _ hq
    have hAct : active n q r v k=true :=
      (active_iff n q r v k).mpr (Or.inl (plusExp_residue n q k hDiv v))
    have hLen : 0<(actualPairs n q r v).length := by
      rw [← activeList_length]
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hk,hAct⟩)
    have P := geometric_exponents_signed_profile x n hn hx hi no_zero_divisors v hB hZ r hp hr hnP
    change (actualPairs n q r v).length=0 ∨
      ((actualPairs n q r v).length=4 ∧ _) ∨ ((actualPairs n q r v).length=5 ∧ _) at P
    rcases P with hh | hh | hh
    · omega
    · exact Or.inr (Or.inl ⟨r,hp,hr,hnP,hh.1,
        four_missing_offset x n hn hx hi no_zero_divisors v hv hZ r hp hr hnP hh.1⟩)
    · exact Or.inl (positive_full_signed_constant _ n hn h0 hN ha hu hs hNon s e hd r hp hr hnP hh.1)
  · have hf (k : Nat) (hk : k<5) : v k%q=0 ∨ v k%q=q-v k%q := by
      by_cases k0 : v k%q=0
      · exact Or.inl k0
      · right
        apply Classical.byContradiction
        intro H
        exact hS ⟨k,hk,by omega,H⟩
    have hFit (k : Nat) (hk : k<5) : natFits n (v k) (v ((k+1)%5)) := by
      have hK : e (((k+1)%5:Nat):Int)=e ((k:Int)+1) := by
        by_cases h : k+1<5
        · rw [Nat.mod_eq_of_lt h,Int.natCast_add_one]
        · have hEq : k=4 := by omega
          subst k
          have hP := hd.2.2.2.1 0
          change e 5=e 0 at hP
          exact hP.symm
      have h1 := hd.2.2.1 (k:Int)
      have h2 := hd.2.2.1 ((k:Int)+1)
      have h := hd.2.2.2.2.2.2 (k:Int)
      unfold natFits
      change _ ≤ (e (((k+1)%5:Nat):Int)).toNat+2*n ∧
        (e (((k+1)%5:Nat):Int)).toNat ≤ _+2*n ∧ 2*n≤(e (k:Int)).toNat+(e (((k+1)%5:Nat):Int)).toNat ∧
        (e (k:Int)).toNat+(e (((k+1)%5:Nat):Int)).toNat≤8*n
      rw [hK]
      have hv1 : (v k:Int)=e (k:Int) := Int.toNat_of_nonneg (by have := h1.1; omega)
      have hv2 : ((e ((k:Int)+1)).toNat:Int)=e ((k:Int)+1) := Int.toNat_of_nonneg (by have := h2.1; omega)
      omega
    obtain ⟨hScale,H⟩ := even_selfnegative_classification x n hn hEven hx hi no_zero_divisors v hv hf hFit hZ hMean
    rcases H with H | H
    · left
      intro k hk
      have h1 := (hd.2.2.1 (k:Int)).1
      have h2 := (hd.2.2.1 0).1
      have he := H k hk
      change (e (k:Int)).toNat=(e 0).toNat at he
      omega
    · exact Or.inr (Or.inr ⟨hScale,H⟩)

end A401089.EvenSelfClassification
