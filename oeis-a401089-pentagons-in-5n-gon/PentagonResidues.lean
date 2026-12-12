import TreeReduction

namespace A401089.PentagonResidues
open Lean.Grind PrimitivePolynomial PolynomialFrobenius RootCharacterSum CRTCharacter GramTensor GenericGram TreeReduction
attribute [local instance] Ring.intCast Semiring.natCast

def plusExp (n : Nat) (e : Nat → Nat) (k : Nat) : Nat := (4*n*k+e k)%(10*n)
def minusExp (n : Nat) (e : Nat → Nat) (k : Nat) : Nat := (4*n*k+(10*n-e k))%(10*n)
def rawTerms (n : Nat) (e : Nat → Nat) : List Nat :=
  pairedTerms ((List.range 5).map (fun k => (plusExp n e k,minusExp n e k)))

theorem rawTerms_bound (n : Nat) (hn : 0<n) (e : Nat → Nat) :
    ∀ a∈rawTerms n e, a<10*n := by
  apply pairedTerms_bound
  intro t ht
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
  exact ⟨Nat.mod_lt _ (by omega),Nat.mod_lt _ (by omega)⟩

theorem rawTerms_length (n : Nat) (e : Nat → Nat) : (rawTerms n e).length=10 := by
  have hl (ps : List (Nat×Nat)) : (pairedTerms ps).length=2*ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [pairedTerms,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil]
      change 2+(pairedTerms ps).length=2*(ps.length+1)
      omega
  rw [rawTerms,hl,List.length_map,List.length_range]

theorem pair_phase (n : Nat) (e : Nat → Nat) (k : Nat) (he : e k≤10*n) :
    (plusExp n e k+minusExp n e k)%(10*n)=(8*n*k)%(10*n) := by
  unfold plusExp minusExp
  rw [← Nat.add_mod]
  have h : 4*n*k+e k+(4*n*k+(10*n-e k))=8*n*k+10*n := by
    have H : 8*n*k=4*n*k+4*n*k := by grind
    omega
  rw [h,Nat.add_mod_right]

theorem pair_opposite (n q : Nat) (hD : q∣n) (e : Nat → Nat) (k : Nat) (he : e k≤10*n) :
    (plusExp n e k+minusExp n e k)%q=0 := by
  have h1 : q∣10*n := Nat.dvd_mul_left_of_dvd hD 10
  have h2 : q∣8*n*k := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd hD 8) k
  rw [← Nat.mod_mod_of_dvd _ h1,pair_phase n e k he,Nat.mod_mod_of_dvd _ h1,Nat.mod_eq_zero_of_dvd h2]

theorem same_residue_cases (a b q r : Nat) (hq : 0<q) (hr : r<q)
    (ho : (a+b)%q=0) :
    ((r+r)%q=0 → (a%q=r ↔ b%q=r)) ∧
    ((r+r)%q≠0 → ¬(a%q=r ∧ b%q=r)) := by
  have H : (a%q+b%q)%q=0 := (Nat.add_mod a b q).symm ▸ ho
  have U : a%q<q := Nat.mod_lt a hq
  have V : b%q<q := Nat.mod_lt b hq
  constructor
  · intro hs
    have hUnique (u v : Nat) (hu : u<q) (hv : v<q) (h1 : (r+u)%q=0) (h2 : (r+v)%q=0) : u=v := by
      have hu' := Nat.mod_add_div (r+u) q
      have hv' := Nat.mod_add_div (r+v) q
      rw [h1,Nat.zero_add] at hu'
      rw [h2,Nat.zero_add] at hv'
      have mul (z : Nat) (hz : z<q) (hZ : (r+z)%q=0) : r+z=0 ∨ r+z=q := by
        by_cases hh : r+z<q
        · rw [Nat.mod_eq_of_lt hh] at hZ
          exact Or.inl hZ
        · have he : r+z=(r+z-q)+q := by omega
          conv at hZ => lhs; rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt (show r+z-q<q by omega)]
          exact Or.inr (by omega)
      rcases mul u hu h1 with hL | hL <;> rcases mul v hv h2 with hR | hR <;> omega
    constructor
    · intro h; rw [h] at H; exact hUnique _ _ V hr H hs
    · intro h; rw [h,Nat.add_comm] at H; exact hUnique _ _ U hr H hs
  · rintro hs ⟨ha,hb⟩
    rw [ha,hb] at H
    exact hs H

theorem normalized_pairs_short (q r : Nat) (ps : List (Nat×Nat))
    (h : ∀ t∈ps, ¬(t.1%q=r ∧ t.2%q=r)) :
    (normalizedTerms q r (pairedTerms ps)).length≤ps.length := by
  induction ps with
  | nil => simp [pairedTerms,normalizedTerms]
  | cons t ts ih =>
    obtain ⟨a,b⟩ := t
    have he := h (a,b) List.mem_cons_self
    have ht := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    change (normalizedTerms q r (a::b::pairedTerms ts)).length≤ts.length+1
    by_cases ha : a%q=r <;> by_cases hb : b%q=r
    · exact False.elim (he ⟨ha,hb⟩)
    · simp [normalizedTerms,ha,hb]; omega
    · simp [normalizedTerms,ha,hb]; omega
    · simp [normalizedTerms,ha,hb]; omega

def selected (q r n : Nat) (e : Nat → Nat) : List Nat :=
  (List.range 5).filter (fun k => decide (plusExp n e k%q=r))

def quotientPair (q n : Nat) (e : Nat → Nat) (k : Nat) : Nat×Nat :=
  (plusExp n e k/q,minusExp n e k/q)

theorem normalized_pairs_selected (q r : Nat) (P : Nat → Nat×Nat) (ks : List Nat)
    (h : ∀ k∈ks, (P k).1%q=r ↔ (P k).2%q=r) :
    normalizedTerms q r (pairedTerms (ks.map P)) =
      pairedTerms ((ks.filter (fun k => decide ((P k).1%q=r))).map
        (fun k => ((P k).1/q,(P k).2/q))) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have he := h k List.mem_cons_self
    have ht := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    by_cases h1 : (P k).1%q=r
    · have h2 := he.mp h1
      simp [pairedTerms,normalizedTerms,h1,h2]; exact ht 
    · have h2 : (P k).2%q≠r := fun hh => h1 (he.mpr hh)
      simp [pairedTerms,normalizedTerms,h1,h2]; exact ht


theorem seven_form (n q m r : Nat) (e : Nat → Nat) (hq : 0<q) (hr : r<q)
    (hm : m=10 ∨ m=30) (hN : 10*n=q*(7*m)) (hD : q∣n)
    (hPhase : ∀ k, 8*n*k=q*(28*(m/5)*k))
    (he : ∀ k, k<5 → e k≤10*n) :
    (normalizedTerms q r (rawTerms n e)).length<7 ∨
      SevenPairCertificate m (normalizedTerms q r (rawTerms n e)) := by
  let P (k : Nat) := (plusExp n e k,minusExp n e k)
  let Q := quotientPair q n e
  let ss := selected q r n e
  have opposite (k : Nat) (hk : k<5) : ((P k).1+(P k).2)%q=0 :=
    pair_opposite n q hD e k (he k hk)
  by_cases hs : (r+r)%q=0
  · right
    have hrSel (k : Nat) (hk : k∈ss) : k<5 ∧ plusExp n e k%q=r := by
      have h : k∈(List.range 5).filter (fun k => decide (plusExp n e k%q=r)) := hk
      exact ⟨List.mem_range.mp (List.mem_filter.mp h).1,
        of_decide_eq_true (List.mem_filter.mp h).2⟩
    have hPs : normalizedTerms q r (rawTerms n e) = pairedTerms (ss.map Q) :=
      normalized_pairs_selected q r P (List.range 5) (fun k hk =>
        (same_residue_cases (P k).1 (P k).2 q r hq hr (opposite k (List.mem_range.mp hk))).1 hs)
    let idx (t : Nat×Nat) : Nat :=
      if h : ∃ k, k∈ss ∧ Q k=t then Classical.choose h else 0
    have W (t : Nat×Nat) (ht : t∈ss.map Q) : idx t∈ss ∧ Q (idx t)=t := by
      obtain ⟨k,hk,heq⟩ := List.mem_map.mp ht
      have h : ∃ k, k∈ss ∧ Q k=t := ⟨k,hk,heq⟩
      unfold idx
      rw [dite_eq_left h]
      exact Classical.choose_spec h
    let c := (r+r)/q
    let s := (4*c)%7
    let offset := m-c
    have H (t : Nat×Nat) (ht : t∈ss.map Q) :
        idx t<5 ∧ (((t.1+s)%7+(t.2+s)%7)%7=0) ∧
          (t.1+t.2)%m=(offset+3*(m/5)*(idx t))%m := by
      have hidx := hrSel _ (W t ht).1
      have hlow : minusExp n e (idx t)%q=r :=
        (same_residue_cases (P (idx t)).1 (P (idx t)).2 q r hq hr
          (opposite _ hidx.1)).1 hs |>.mp hidx.2
      have hSum := pair_phase n e (idx t) (he _ hidx.1)
      rw [hN,hPhase] at hSum
      have hPair := seven_phase_certificate_pair
        (plusExp n e (idx t)) (minusExp n e (idx t)) q m r (idx t) hq hr hm hidx.2 hlow hSum
      refine ⟨hidx.1,?_⟩
      change (((Q (idx t)).1+s)%7+((Q (idx t)).2+s)%7)%7=0 ∧
        ((Q (idx t)).1+(Q (idx t)).2)%m=(offset+3*(m/5)*(idx t))%m at hPair
      simpa only [(W t ht).2] using hPair
    refine ⟨ss.map Q,s,offset,idx,hPs,?_,Nat.mod_lt _ (by decide),?_,?_,?_⟩
    · rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ (List.range 5)) (by simp)
    · exact fun t ht => (H t ht).2.1
    · exact fun t ht => ⟨(H t ht).1,(H t ht).2.2⟩
    · intro t ht u hu hIdx
      rw [← (W t ht).2, ← (W u hu).2, hIdx]
  · left
    have hh := normalized_pairs_short q r ((List.range 5).map P) (fun t ht => by
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
      exact (same_residue_cases (P k).1 (P k).2 q r hq hr (opposite k (List.mem_range.mp hk))).2 hs)
    rw [List.length_map,List.length_range] at hh
    exact Nat.lt_of_le_of_lt hh (by decide)


theorem gcd_prime_or_one (n p : Nat) (hp : Prime p) : n.gcd p=1 ∨ n.gcd p=p :=
  hp.2 _ (Nat.gcd_dvd_right _ _)

theorem prime_three : Prime 3 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have h1 := Nat.pos_of_dvd_of_pos hd (by decide : 0<3)
  have h2 := Nat.le_of_dvd (by decide : 0<3) hd
  have he : d≠2 := by intro e; subst d; exact (by decide : ¬2∣3) hd
  omega

theorem pentagon_residue_split {A : Type} [CommRing A] (x : A) (n : Nat) (hn : 0<n)
    (hx : IsExactRoot x (10*n))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (e : Nat → Nat) (he : ∀ k, k<5 → e k≤10*n)
    (hzero : sumR (rawTerms n e) (fun k => x^k)=0) :
    let d := n.gcd 3
    let q := n/d
    IsExactRoot (x^q) (10*d) ∧
       ∀ r, r<q → sumR (normalizedTerms q r (rawTerms n e)) (fun j => (x^q)^j)=0 := by
  have H := ten_powers_split_normalized_sums x n hn hx hInt dom (rawTerms n e)
    (by simp [rawTerms_length]) (rawTerms_bound n hn e) hzero
  let d := n.gcd 3
  let d7 := n.gcd 7
  have hg : Nat.gcd n 21=d*d7 := Nat.Coprime.gcd_mul n (by decide : Nat.Coprime 3 7)
  rcases gcd_prime_or_one n 7 prime_seven with h7 | h7
  · have ht : Nat.gcd n 21=d := by rw [hg,show d7=1 from h7,Nat.mul_one]
    dsimp only at H ⊢
    rw [ht] at H
    exact H
  · have ht : Nat.gcd n 21=d*7 := by rw [hg,show d7=7 from h7]
    have hD : d=1 ∨ d=3 := gcd_prime_or_one n 3 prime_three
    let q := n/(d*7)
    let m := 10*d
    have hM : m=10 ∨ m=30 := by rcases hD with h | h <;> simp [m,h]
    have hdiv : d*7∣n := ht ▸ Nat.gcd_dvd_left n 21
    have hN : q*(d*7)=n := Nat.div_mul_cancel hdiv
    have hq : 0<q := by
      exact Nat.div_pos (Nat.le_of_dvd hn hdiv) (by rcases hD with h | h <;> simp [h])
    have hN' : 10*n=q*(7*m) := by rw [← hN]; unfold m; grind
    have hPhase (k : Nat) : 8*n*k=q*(28*(m/5)*k) := by
      rw [← hN]
      have hmN : 28*(m/5)=8*(d*7) := by
        rcases hD with h | h <;> simp [m,h]
      rw [hmN]
      grind
    have hSplit (i : Nat) (hi : i<q) :
        sumR (normalizedTerms q i (rawTerms n e)) (fun j => (x^q)^j)=0 := by
      dsimp only at H
      rw [ht] at H
      exact H.2 i hi
    have hOut := seven_split_after_first_split x q m hq hM (hN' ▸ hx) hInt dom (rawTerms n e)
      (fun k hk => hN' ▸ rawTerms_bound n hn e k hk) hSplit
      (fun i hi => seven_form n q m i e hq hi hM hN' ⟨d*7,hN.symm⟩ hPhase he)
    have eQ : q*7=n/d := by
      change q*7=n/d
      have hNd : n=(q*7)*d := by rw [← hN,Nat.mul_assoc,Nat.mul_comm 7 d]
      rw [hNd,Nat.mul_div_cancel _ (by rcases hD with h | h <;> simp [h])]
    rw [eQ] at hOut
    exact hOut

end A401089.PentagonResidues
