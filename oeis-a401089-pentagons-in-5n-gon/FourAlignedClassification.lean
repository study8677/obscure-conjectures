import FourFiniteExponents
import FullPhaseAssembly
import FourMissing

namespace A401089.FourAlignedClassification
open Lean.Grind RootCharacterSum PolynomialFrobenius TreeReduction PentagonResidues SignedPairAssembly
open NonSelfResidues FourFiniteExponents FullPhaseAssembly FourMissing
attribute [local instance] Ring.intCast Semiring.natCast

def indices : List Nat := [0,1,2,4]
def relative (m b v : Nat) := (v+(m-b))%m

theorem relative_zero (m b : Nat) (hb : b≤m) : relative m b b=0 := by
  unfold relative
  rw [show b+(m-b)=m by omega,Nat.mod_self]

theorem relative_power {A : Type} [CommRing A] (z : A) (m b u : Nat) (_hb : b≤m)
    (hz : z^m=1) :
    z^(relative m b u)=z^(m-b)*z^u := by
  unfold relative
  rw [← root_exponent z m _ hz,Semiring.pow_add,CommSemiring.mul_comm]

theorem prod_of_congruence {A : Type} [CommRing A] (z : A) (m u v t : Nat)
    (hz : z^m=1) (hh : (u+v+1)%m=t%m) :
    z^u*z^v*z=z^t := by
  calc
    _ = z^(u+v+1) := by rw [Semiring.pow_add,Semiring.pow_add,Semiring.pow_one]
    _ = _ := by rw [root_exponent z m (u+v+1) hz,hh,← root_exponent z m t hz]

theorem relative_opposite_power {A : Type} [CommRing A] (z : A) (m u v b c t : Nat)
    (hm : 0<m) (hz : z^m=1) (hb : b≤m) (hc : c≤m)
    (h0 : (b+c+1)%m=0) (h1 : (u+v+1)%m=t%m) :
    z^(relative m c v)=z^((t+m-relative m b u)%m) := by
  have h00 : (b+c+1)%m=0%m := by simp [h0]
  have hP := prod_of_congruence z m b c 0 hz h00
  rw [Semiring.pow_zero] at hP
  have hQ := prod_of_congruence z m u v t hz h1
  have hiB : z^b*z^(m-b)=1 := by rw [← Semiring.pow_add,show b+(m-b)=m by omega,hz]
  have hiC : z^c*z^(m-c)=1 := by rw [← Semiring.pow_add,show c+(m-c)=m by omega,hz]
  have hZ : z^(m-b)*z^(m-c)=z := by
    calc
      _ = (z^(m-b)*z^(m-c))*(z^b*z^c*z) := by rw [hP,Semiring.mul_one]
      _ = (z^b*z^(m-b))*(z^c*z^(m-c))*z := by grind
      _ = _ := by rw [hiB,hiC,Semiring.one_mul,Semiring.one_mul]
  let j := relative m b u
  have hj : j<m := Nat.mod_lt _ hm
  have e1 : z^j*z^(relative m c v)=z^t := by
    rw [relative_power z m b u hb hz,relative_power z m c v hc hz]
    calc
      _ = z^u*z^v*(z^(m-b)*z^(m-c)) := by grind
      _ = _ := by rw [hZ,hQ]
  have e2 : z^j*z^((t+m-j)%m)=z^t := by
    rw [← root_exponent z m _ hz,← Semiring.pow_add,
      show j+(t+m-j)=t+m by omega,Semiring.pow_add,hz,Semiring.mul_one]
  exact root_left_cancel z _ _ m j hm hz (e1.trans e2.symm)

theorem relative_sum_zero {A : Type} [CommRing A] (z : A) (m b : Nat) (hb : b≤m)
    (hz : z^m=1) (ks : List Nat) (f : Nat→Nat) (h : sumR ks (fun k => z^(f k))=0) :
    sumR ks (fun k => z^(relative m b (f k)))=0 := by
  have he (j : Nat) (_hj : j∈ks) : z^(relative m b (f j))=z^(m-b)*z^(f j) :=
    relative_power z m b (f j) hb hz
  rw [sumR_congr _ _ _ he,sumR_mul,h,Semiring.mul_zero]

theorem normalized_shape {A : Type} [CommRing A]
    (z : A) (D : Nat) (hD : D=1 ∨ D=3) (hz : IsExactRoot z (10*D))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (u v : Nat→Nat) (hB : ∀ k∈indices, u k<10*D ∧ v k<10*D)
    (hP : ∀ k∈indices,(u k+v k+1)%(10*D)=(8*D*k)%(10*D))
    (hL : sumR indices (fun k => z^(u k))=0)
    (hR : sumR indices (fun k => z^(v k))=0) :
    let r := fun k => relative (10*D) (u 0) (u k)
    shape D (r 1) (r 2) (r 4) := by
  let m := 10*D
  let a := fun k => relative m (u 0) (u k)
  let b := fun k => relative m (v 0) (v k)
  have hm : 0<m := by omega
  have hu := Nat.le_of_lt (hB 0 (by simp [indices])).1
  have hv := Nat.le_of_lt (hB 0 (by simp [indices])).2
  have ha0 : a 0=0 := relative_zero m (u 0) hu
  have p0 := hP 0 (by simp [indices])
  simp only [Nat.mul_zero,Nat.zero_mod] at p0
  have h1 := relative_sum_zero z m (u 0) hu hz.1 indices u hL
  have h2 := relative_sum_zero z m (v 0) hv hz.1 indices v hR
  change sumR indices (fun k => z^(a k))=0 at h1
  have eq (k : Nat) (hk : k∈indices) : z^(b k)=z^(opposite D k (a k)) :=
    relative_opposite_power z m (u k) (v k) (u 0) (v 0) (8*D*k) hm hz.1 hu hv p0 (hP k hk)
  change sumR indices (fun k => z^(b k))=0 at h2
  rw [sumR_congr _ _ _ eq] at h2
  have q0 : opposite D 0 (a 0)=0 := by simp [opposite,ha0]
  have S1 : sumR [0,a 1,a 2,a 4] (fun j => z^j)=0 := by
    simpa only [indices,sumR,List.foldr_cons,List.foldr_nil,ha0] using h1
  have S2 : sumR [0,opposite D 1 (a 1),opposite D 2 (a 2),opposite D 4 (a 4)] (fun j => z^j)=0 := by
    simpa only [indices,sumR,List.foldr_cons,List.foldr_nil,q0] using h2
  exact four_exact_shape z D _ _ _ hD hz hInt dom
    (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) S1 S2


theorem oriented_congruence (n q r D k : Nat) (hN : n=q*D) (hq : 0<q)
    (hr0 : 0<r) (hr : r<q) (hD : D=1 ∨ D=3)
    (e : Nat→Nat) (he : e k≤10*n)
    (p : Nat×Nat) (hp : actualChoice n q r e k=some p) :
    (p.1+p.2+1)%(10*D)=(8*D*k)%(10*D) := by
  have d : q∣n := ⟨D,hN⟩
  have hb := pair_opposite n q d e k he
  have hP := pair_phase n e k he
  have H : 10*n=q*(10*D) := by rw [hN]; grind
  have J : 8*n*k=q*(8*D*k) := by rw [hN]; grind
  rw [H,J] at hP
  have t : r+(q-r)=q := by omega
  rcases choosePair_some _ _ _ _ p hp with ⟨ha,rfl⟩ | ⟨ha,rfl⟩
  · have hg := residue_partner _ _ q r hq hr0 hr hb ha
    have h := quotient_sum_distinct_residues _ _ q r (q-r) (10*D) _ hq (by omega) ha hg hP
    rwa [t,Nat.div_self hq] at h
  · have hg := residue_partner _ _ q r hq hr0 hr (by rwa [Nat.add_comm]) ha
    rw [Nat.add_comm] at hP
    have h := quotient_sum_distinct_residues _ _ q r (q-r) (10*D) _ hq (by omega) ha hg hP
    rwa [t,Nat.div_self hq] at h

theorem aligned_shape {A : Type} [CommRing A] (x : A) (n : Nat) (hn : 0<n)
    (hx : IsExactRoot x (10*n))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (e : Nat→Nat) (he : ∀ k,k<5 → e k≤10*n)
    (hz : sumR (rawTerms n e) (fun k => x^k)=0)
    (r : Nat) (hr0 : 0<r) (hr : r<n/(n.gcd 3)) (hne : r≠n/(n.gcd 3)-r)
    (hActive : ∀ k,k<5 → (active n (n/(n.gcd 3)) r e k=true ↔ k≠3)) :
    let D := n.gcd 3
    let q := n/D
    let m := 10*D
    let u := fun k => (resolved (actualChoice n q r e) k).1
    shape D (relative m (u 0) (u 1)) (relative m (u 0) (u 2)) (relative m (u 0) (u 4)) := by
  let D := n.gcd 3
  let q := n/D
  let P := actualChoice n q r e
  let u := fun k => (resolved P k).1
  let v := fun k => (resolved P k).2
  let m := 10*D
  change r<q at hr
  have hq : 0<q := by omega
  have hD : D=1 ∨ D=3 := gcd_prime_or_one n 3 prime_three
  have hN : n=q*D := (Nat.div_mul_cancel (Nat.gcd_dvd_left n 3)).symm
  have hM : q*m=10*n := by unfold m; rw [hN]; grind
  have hg (k : Nat) (hk : k∈indices) : k<5 ∧ k≠3 := by
    simp [indices] at hk
    omega
  have hSome (k : Nat) (hk : k∈indices) : P k=some (resolved P k) := by
    have hh := (hActive k (hg k hk).1).mpr (hg k hk).2
    change (P k).isSome=true at hh
    cases hp : P k <;> simp [resolved,hp] at hh ⊢
  have hNone : P 3=none := by
    cases hp : P 3 with
    | none => rfl
    | some p =>
      have H : active n q r e 3=true := by
        change (P 3).isSome=true; simp [hp]
      exact False.elim (((hActive 3 (by decide)).mp H) rfl)
  have hList : actualPairs n q r e=indices.map (resolved P) := by
    have h0 := hSome 0 (by simp [indices])
    have h1 := hSome 1 (by simp [indices])
    have h2 := hSome 2 (by simp [indices])
    have h4 := hSome 4 (by simp [indices])
    change ([0,1,2,3,4] : List Nat).filterMap P=indices.map (resolved P)
    simp [indices,h0,h1,h2,h4,hNone]
  have HP := actualPairs_projection n q r e hq ⟨D,hN⟩ hr0 hr hne he
  have hDiv (k : Nat) (hk : k∈rawTerms n e) : k<q*m := by rw [hM]; exact rawTerms_bound n hn e k hk
  have hB (k : Nat) (hk : k∈indices) : u k<m ∧ v k<m := by
    have hm : resolved P k∈actualPairs n q r e := hList.symm ▸ List.mem_map.mpr ⟨k,hk,rfl⟩
    have h1 : u k∈normalizedTerms q r (rawTerms n e) := HP.1 ▸
      List.mem_map.mpr ⟨resolved P k,hm,rfl⟩
    have h2 : v k∈normalizedTerms q (q-r) (rawTerms n e) := HP.2 ▸
      List.mem_map.mpr ⟨resolved P k,hm,rfl⟩
    exact ⟨normalizedTerms_bounded _ _ _ hq _ hDiv _ h1,normalizedTerms_bounded _ _ _ hq _ hDiv _ h2⟩
  let z := x^q
  obtain ⟨hX,hAll⟩ := pentagon_residue_split x n hn hx hInt dom e he hz
  apply normalized_shape z D hD hX hInt dom u v hB
  · intro k hk
    exact oriented_congruence n q r D k hN hq hr0 hr hD e (he _ (hg k hk).1) _ (hSome k hk)
  · have hl := hAll r hr
    rw [← HP.1,hList,List.map_map,sumR_map] at hl
    exact hl
  · have hr' : q-r<q := Nat.sub_lt hq hr0
    have hl := hAll (q-r) hr'
    rw [← HP.2,hList,List.map_map,sumR_map] at hl
    exact hl

theorem selected_relative_unweight {A : Type} [CommRing A] (x : A)
    (n q D r k l v a b c δ : Nat) (hN : n=q*D) (hn : 0<n)
    (hx : x^(10*n)=1) (ha : a=(4*n*k+l)%(10*n)) (hb : b=v%(10*n))
    (haR : a%q=r) (hbR : b%q=r) (hB : b/q≤10*D)
    (hRel : relative (10*D) (b/q) (a/q)=c)
    (hShift : ∃ v,4*n*k+δ=q*c+(10*n)*v) :
    x^l=x^(v+δ) := by
  let m := 10*D
  let z := x^q
  have hM : q*m=10*n := by unfold m; rw [hN]; grind
  have hZ : z^m=1 := by rw [show z^m=x^(q*m) by exact pow_power x q m,hM,hx]
  have hA : a=r+q*(a/q) := by have G := Nat.mod_add_div a q; rwa [haR,eq_comm] at G
  have hB' : b=r+q*(b/q) := by have G := Nat.mod_add_div b q; rwa [hbR,eq_comm] at G
  have hRelX := relative_power z m (b/q) (a/q) hB hZ
  change relative m (b/q) (a/q)=c at hRel
  rw [hRel] at hRelX
  have hInv : z^(b/q)*z^(m-b/q)=1 := by
    rw [← Semiring.pow_add,show b/q+(m-b/q)=m by omega,hZ]
  have hPhase : z^(a/q)=z^(b/q)*z^c := by
    rw [hRelX,← Semiring.mul_assoc,hInv,Semiring.one_mul]
  have hProd : x^a=x^b*(x^(4*n*k)*x^δ) := by
    have hP : x^(4*n*k)*x^δ=z^c := by
      obtain ⟨i,he⟩ := hShift
      rw [← Semiring.pow_add,he,Semiring.pow_add,← pow_power x (10*n) i,hx,Semiring.one_pow,Semiring.mul_one,← pow_power x q c]
    rw [hP,hA,hB',Semiring.pow_add,Semiring.pow_add,← pow_power x q (a/q),← pow_power x q (b/q)]
    change x^r*z^(a/q)=(x^r*z^(b/q))*z^c
    rw [hPhase]; grind
  rw [ha,hb,← root_exponent x (10*n) _ hx,← root_exponent x (10*n) _ hx,
    Semiring.pow_add] at hProd
  apply root_left_cancel x _ _ (10*n) (4*n*k) (by omega) hx
  rw [Semiring.pow_add]
  exact hProd.trans (by grind)


theorem aligned_unweighted {A : Type} [CommRing A] (x : A) (n : Nat) (hn : 0<n)
    (hx : IsExactRoot x (10*n))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (e : Nat→Nat) (he : ∀ k,k<5 → e k≤10*n)
    (hz : sumR (rawTerms n e) (fun k => x^k)=0)
    (r : Nat) (hr0 : 0<r) (hr : r<n/(n.gcd 3)) (hne : r≠n/(n.gcd 3)-r)
    (hActive : ∀ k,k<5 → (active n (n/(n.gcd 3)) r e k=true ↔ k≠3)) :
    let w := signedOffset n (n/(n.gcd 3)) r e
    (x^(w 1)=x^(w 0+8*n) ∧ x^(w 2)=x^(w 0+7*n) ∧ x^(w 4)=x^(w 0+n)) ∨
    (x^(w 1)=x^(w 0+2*n) ∧ x^(w 2)=x^(w 0+3*n) ∧ x^(w 4)=x^(w 0+9*n)) := by
  let D := n.gcd 3
  let q := n/D
  let m := 10*D
  let f := actualChoice n q r e
  let w := signedOffset n q r e
  let y := selectedExponent n q r e
  let u := fun k => (resolved f k).1
  let rel := fun k => relative m (u 0) (u k)
  change r<q at hr
  have hq : 0<q := by omega
  have hnq : n=q*D := (Nat.div_mul_cancel (Nat.gcd_dvd_left n 3)).symm
  have hxq : 10*n=q*m := by unfold m; rw [hnq]; grind
  have hS := aligned_shape x n hn hx hInt dom e he hz r hr0 hr hne hActive
  change shape D (rel 1) (rel 2) (rel 4) at hS
  have hSome (k : Nat) (hk : k<5) (h3 : k≠3) : f k=some (resolved f k) := by
    have H := (hActive k hk).mpr h3
    change (f k).isSome=true at H
    cases heq : f k <;> simp [resolved,heq] at H ⊢
  have info (k : Nat) (hk : k<5) (h3 : k≠3) : y k%q=r ∧ y k/q=u k :=
    selectedExponent_info n q r e k _ (hSome k hk h3)
  have b0 : y 0=w 0%(10*n) := by simp [y,selectedExponent,w]
  have hb : y 0/q≤m := by
    apply Nat.le_of_lt
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    rw [Nat.mul_comm m q,← hxq]
    exact Nat.mod_lt _ (by omega)
  have unweight (k c δ : Nat) (hk : k<5) (hk3 : k≠3) (hc : rel k=c)
      (hδ : ∃ i,4*n*k+δ=q*c+10*n*i) :
      x^(w k)=x^(w 0+δ) := by
    apply selected_relative_unweight x n q D r k (w k) (w 0) (y k) (y 0) c δ hnq hn hx.1 rfl b0
      (info k hk hk3).1 (info 0 (by decide) (by decide)).1 hb _ hδ
    rw [(info k hk hk3).2,(info 0 (by decide) (by decide)).2]
    exact hc
  have scalar (t : Nat) : q*(t*D)=t*n := by rw [hnq]; grind
  rcases hS with h | h
  · left
    refine ⟨unweight 1 (2*D) (8*n) (by decide) (by decide) h.1 ⟨1,?_⟩,
      unweight 2 (5*D) (7*n) (by decide) (by decide) h.2.1 ⟨1,?_⟩,
      unweight 4 (7*D) n (by decide) (by decide) h.2.2 ⟨1,?_⟩⟩ <;> rw [scalar] <;> omega
  · right
    refine ⟨unweight 1 (6*D) (2*n) (by decide) (by decide) h.1 ⟨0,?_⟩,
      unweight 2 D (3*n) (by decide) (by decide) h.2.1 ⟨1,?_⟩,
      unweight 4 (5*D) (9*n) (by decide) (by decide) h.2.2 ⟨2,?_⟩⟩
    · rw [scalar]; omega
    · rw [← hnq]; omega
    · rw [scalar]; omega

end A401089.FourAlignedClassification
