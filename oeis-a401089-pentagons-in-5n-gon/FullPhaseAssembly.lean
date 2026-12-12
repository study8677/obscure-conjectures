import SignedPairAssembly
import AffinePhase
import EvenSemanticLink

namespace A401089.FullPhaseAssembly
open Lean.Grind SignedPairAssembly NonSelfResidues PentagonResidues FiveBucketProfile FiveBucketAlgebra
open PrimitivePolynomial PolynomialFrobenius RootCharacterSum TreeReduction CRTCharacter GenericGram
attribute [local instance] Ring.intCast Semiring.natCast

def resolved (f : Nat → Option (Nat×Nat)) (k : Nat) : Nat×Nat :=
  (f k).getD (0,0)

theorem full_resolved (f : Nat→Option (Nat×Nat)) (hL : ((List.range 5).filterMap f).length=5)
    (k : Nat) (hk : k<5) : f k=some (resolved f k) := by
  cases he : f k with
  | none =>
    have h : ((List.range 5).filterMap f).length<(List.range 5).length :=
      List.length_filterMap_lt_length_iff_exists.mpr ⟨k,List.mem_range.mpr hk,he⟩
    rw [hL,List.length_range] at h
    exact False.elim (Nat.lt_irrefl _ h)
  | some p => simp [resolved,he]

theorem resolved_mem (f : Nat→Option (Nat×Nat)) (hL : ((List.range 5).filterMap f).length=5)
    (k : Nat) (hk : k<5) : resolved f k∈(List.range 5).filterMap f :=
  List.mem_filterMap.mpr ⟨k,List.mem_range.mpr hk,full_resolved f hL k hk⟩

def unweightedLabel (D : Nat) (f : Nat→Option (Nat×Nat)) (k : Nat) : Fin 5 :=
  ⟨(leftLabel D (resolved f k).1+10-2*k)%5,Nat.mod_lt _ (by decide)⟩

theorem full_masks_counts (D : Nat) (hD : D=1 ∨ D=3) (f : Nat→Option (Nat×Nat))
    (hF : fullCount (((List.range 5).filterMap f).map Prod.fst))
    (hG : fullCount (((List.range 5).filterMap f).map Prod.snd)) :
    (∀ j, j<5 → (leftMask D f).count j=1) ∧ (∀ j, j<5 → (rightMask D f).count j=1) := by
  constructor
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := left_label_surj D j hD hj
    exact (mask_counts D f hD i hi).1.trans (hF i hi)
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := right_label_surj D j hD hj
    exact (mask_counts D f hD i hi).2.trans (hG i hi)

theorem masks_bounded (D : Nat) (f : Nat→Option (Nat×Nat)) (hL : ((List.range 5).filterMap f).length=5) :
    (∀ j∈leftMask D f,j<5) ∧ (∀ j∈rightMask D f,j<5) := by
  constructor
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    rw [full_resolved f hL k (List.mem_range.mp hk)]
    exact Nat.mod_lt _ (by decide)
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    rw [full_resolved f hL k (List.mem_range.mp hk)]
    exact Nat.mod_lt _ (by decide)

theorem nodup_of_bounded_count (xs : List Nat) (hB : ∀ j∈xs,j<5) (hC : ∀ j, j<5 → xs.count j=1) :
    xs.Nodup := by
  apply List.nodup_iff_count.mpr
  intro j
  by_cases H : j<5
  · rw [hC j H]; exact Nat.le_refl _
  · rw [List.count_eq_zero.mpr (fun hk => H (hB j hk))]
    decide

theorem full_phase_mask (D : Nat) (f : Nat→Option (Nat×Nat))
    (hL : ((List.range 5).filterMap f).length=5)
    (hRef : reflected (leftMask D f)=rightMask D f) :
    let v := PentagonAffine.vec (unweightedLabel D f 0) (unweightedLabel D f 1)
      (unweightedLabel D f 2) (unweightedLabel D f 3) (unweightedLabel D f 4)
    PentagonAffine.phase false v=leftMask D f ∧ PentagonAffine.phase true v=rightMask D f := by
  let as := List.range 5
  have hV : PentagonAffine.vec (unweightedLabel D f 0) (unweightedLabel D f 1)
      (unweightedLabel D f 2) (unweightedLabel D f 3) (unweightedLabel D f 4)=
      as.map (fun j => (unweightedLabel D f j).val) := rfl
  dsimp only
  rw [hV]
  constructor
  · unfold PentagonAffine.phase leftMask
    change List.zipWith _ as (as.map (fun j => (unweightedLabel D f j).val))=_
    rw [List.zipWith_map_right,List.zipWith_self]
    apply List.map_congr_left
    intro k hk
    have hh : k<5 := List.mem_range.mp hk
    rw [full_resolved f hL k hh]
    change ((leftLabel D (resolved f k).1+10-2*k)%5+2*k)%5=leftLabel D (resolved f k).1
    have hB : leftLabel D (resolved f k).1<5 := Nat.mod_lt _ (by decide)
    omega
  · rw [← hRef]
    unfold PentagonAffine.phase reflected leftMask
    change List.zipWith _ as (as.map (fun j => (unweightedLabel D f j).val))=
      List.zipWith _ as (as.map (fun k => code (fun p => leftLabel D p.1) (f k)))
    rw [List.zipWith_map_right,List.zipWith_self,List.zipWith_map_right,List.zipWith_self]
    apply List.map_congr_left
    intro k hk
    have hh : k<5 := List.mem_range.mp hk
    rw [full_resolved f hL k hh]
    let u := leftLabel D (resolved f k).1
    have hu : u<5 := Nat.mod_lt _ (by decide)
    change (5-(u+10-2*k)%5+2*k)%5=(if u<5 then (20+4*k-u)%5 else 5)
    rw [ite_eq_left hu]
    omega

theorem full_phase_affine (D : Nat) (hD : D=1 ∨ D=3) (f : Nat→Option (Nat×Nat))
    (hL : ((List.range 5).filterMap f).length=5)
    (hRef : reflected (leftMask D f)=rightMask D f)
    (hF : fullCount (((List.range 5).filterMap f).map Prod.fst))
    (hG : fullCount (((List.range 5).filterMap f).map Prod.snd)) :
    ∃ s : Nat, (s=0 ∨ s=1 ∨ s=4) ∧
      ∀ k, k<5 → leftLabel D (resolved f k).1=(leftLabel D (resolved f 0).1+(2+s)*k)%5 := by
  let m := unweightedLabel D f
  have hh := full_phase_mask D f hL hRef
  obtain ⟨hC,hE⟩ := full_masks_counts D hD f hF hG
  obtain ⟨hB,hT⟩ := masks_bounded D f hL
  have hx := nodup_of_bounded_count _ hB hC
  have hy := nodup_of_bounded_count _ hT hE
  have h := (PentagonAffine.classification (m 0) (m 1) (m 2) (m 3) (m 4)).mp
    ⟨hh.1.symm ▸ hx,hh.2.symm ▸ hy⟩
  have convert (s : Fin 5)
      (H : PentagonAffine.vec (m 0) (m 1) (m 2) (m 3) (m 4) = PentagonAffine.affine (m 0) s) :
      ∀ k, k<5 → leftLabel D (resolved f k).1=(leftLabel D (resolved f 0).1+(2+s.val)*k)%5 := by
    intro k hk
    have HM : (List.range 5).map (fun j => (m j).val) =
        (List.range 5).map (fun j => ((m 0).val+s.val*j)%5) := H
    have hi (l : List Nat) (g : Nat→Nat) (hk : k<l.length) :
        (l.map g)[k]! = g (l[k]'hk) := by
      rw [getElem!_pos _ _ (by simpa using hk),List.getElem_map]
    have hl : k<(List.range 5).length := by simpa
    have hK := congrArg (fun a : List Nat => a[k]!) HM
    rw [hi _ _ hl,hi _ _ hl,List.getElem_range] at hK
    let U (j : Nat) := leftLabel D (resolved f j).1
    have b0 : U 0<5 := Nat.mod_lt _ (by decide)
    have bk : U k<5 := Nat.mod_lt _ (by decide)
    change (U k+10-2*k)%5=((U 0+10-2*0)%5+s.val*k)%5 at hK
    change U k=(U 0+(2+s.val)*k)%5
    rw [Nat.add_mul]
    omega
  rcases h with h | h | h
  · exact ⟨0,Or.inl rfl,convert 0 h⟩
  · exact ⟨1,Or.inr (Or.inl rfl),convert 1 h⟩
  · exact ⟨4,Or.inr (Or.inr rfl),convert 4 h⟩


theorem full_constant_complement {A : Type} [CommRing A]
    (x : A) (D : Nat) (hD : D=1 ∨ D=3) (hx : IsExactRoot x (10*D))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Nat→Option (Nat×Nat)) (hLen : ((List.range 5).filterMap f).length=5)
    (hF : fullCount (((List.range 5).filterMap f).map Prod.fst))
    (hB : ∀ t∈(List.range 5).filterMap f,t.1<10*D)
    (hZ : sumR (((List.range 5).filterMap f).map Prod.fst) (fun k => x^k)=0) :
    ∀ k,k<5 → (resolved f k).1%(2*D)=(resolved f 0).1%(2*D) := by
  let m := 2*D
  let z := x^5
  let ts := ((List.range 5).filterMap f).map Prod.fst
  have hM : 1<m := by omega
  have H : 5*m=10*D := by unfold m; omega
  have hX : IsExactRoot x (5*m) := H.symm ▸ hx
  have hz : IsExactRoot z m := root_power_block x 5 m (by decide) hX
  have hC : Nat.Coprime 5 m := by rcases hD with rfl | rfl <;> decide
  obtain ⟨T⟩ := factorTree_exists m hM
  have hBound (v : Nat) (hv : v∈ts) : v<5*m := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    rw [H]
    exact hB t ht
  have hEq := full_bucket_powers_equal z m hz.1 ts hF
    (prime_axis_bucket_sums_equal x z 5 m prime_five T hM hC hX hz hInt dom ts hBound hZ)
  intro k hk
  let u := (resolved f k).1
  let v := (resolved f 0).1
  have hu : u∈ts := List.mem_map.mpr ⟨_,resolved_mem f hLen k hk,rfl⟩
  have hv : v∈ts := List.mem_map.mpr ⟨_,resolved_mem f hLen 0 (by decide),rfl⟩
  have he := (hEq u hu).trans (hEq v hv).symm
  rw [root_exponent z m u hz.1,root_exponent z m v hz.1] at he
  exact exact_root_power_injective z m _ _ (by omega) hz
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) he

theorem mod_affine_lift (D u v k : Nat) (hD : D=1 ∨ D=3)
    (hu : u<10*D) (h1 : u%(2*D)=v%(2*D))
    (h2 : leftLabel D u=(leftLabel D v+k)%5) :
    u=(v+2*D*k)%(10*D) := by
  let d := 2*D
  let m := 10*D
  have hM : m=d*5 := by unfold m d; omega
  have hP : 0<m := by omega
  have hD' : 1<d := by omega
  have hC : Nat.Coprime d 5 := by rcases hD with rfl | rfl <;> decide
  have hU : u<m := hu
  have hG : (v+d*k)%m<m := Nat.mod_lt _ hP
  rw [hM] at hU hG
  have hModD : d∣m := ⟨5,hM⟩
  have hMod5 : 5∣m := ⟨d,by rw [hM,Nat.mul_comm]⟩
  have hE1 : u%d=((v+d*k)%m)%d := by
    rw [Nat.mod_mod_of_dvd _ hModD,Nat.add_mul_mod_self_left]
    exact h1
  have hE2 : u%5=((v+d*k)%m)%5 := by
    rw [Nat.mod_mod_of_dvd _ hMod5]
    rcases hD with rfl | rfl
    · change (3*u)%5=((3*v)%5+k)%5 at h2
      change u%5=(v+2*k)%5
      omega
    · simp only [leftLabel,labelScale,show (3:Nat)≠1 by decide,ite_false,Nat.one_mul] at h2
      change u%5=(v+6*k)%5
      omega
  rw [hM] at hE1 hE2
  change u=(v+d*k)%m
  rw [hM]
  exact residue_pair_unique d 5 u ((v+d*k)%(d*5)) hD' (by decide) hC hU hG hE1 hE2

theorem full_exponents_affine {A : Type} [CommRing A]
    (x : A) (D : Nat) (hD : D=1 ∨ D=3) (hx : IsExactRoot x (10*D))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Nat→Option (Nat×Nat)) (hLen : ((List.range 5).filterMap f).length=5)
    (hRef : reflected (leftMask D f)=rightMask D f)
    (hF : fullCount (((List.range 5).filterMap f).map Prod.fst))
    (hG : fullCount (((List.range 5).filterMap f).map Prod.snd))
    (hB : ∀ t∈(List.range 5).filterMap f,t.1<10*D)
    (hZ : sumR (((List.range 5).filterMap f).map Prod.fst) (fun k => x^k)=0) :
    ∃ s : Nat, (s=0 ∨ s=1 ∨ s=4) ∧ ∀ k,k<5 →
      (resolved f k).1=((resolved f 0).1+(2*D)*(2+s)*k)%(10*D) := by
  have hc := full_constant_complement x D hD hx hInt dom f hLen hF hB hZ
  obtain ⟨s,hS,ht⟩ := full_phase_affine D hD f hLen hRef hF hG
  refine ⟨s,hS,?_⟩
  intro k hk
  have h := mod_affine_lift D _ _ ((2+s)*k) hD (hB _ (resolved_mem f hLen k hk))
    (hc k hk) (ht k hk)
  rw [Nat.mul_assoc]
  exact h


def signedOffset (n q r : Nat) (e : Nat→Nat) (k : Nat) : Nat :=
  if plusExp n e k%q=r then e k else 10*n-e k

def selectedExponent (n q r : Nat) (e : Nat→Nat) (k : Nat) : Nat :=
  (4*n*k+signedOffset n q r e k)%(10*n)

theorem selectedExponent_info (n q r : Nat) (e : Nat→Nat) (k : Nat) (t : Nat×Nat)
    (h : actualChoice n q r e k=some t) :
    selectedExponent n q r e k%q=r ∧ selectedExponent n q r e k/q=t.1 := by
  unfold actualChoice choosePair at h
  unfold selectedExponent signedOffset
  split at h
  · rename_i hp
    rw [ite_eq_left hp]
    exact ⟨hp,congrArg Prod.fst (Option.some.inj h)⟩
  · rename_i hp
    rw [ite_eq_right hp]
    split at h
    · rename_i hm
      exact ⟨hm,congrArg Prod.fst (Option.some.inj h)⟩
    · contradiction

theorem weighted_affine_unweight {A : Type} [CommRing A] (x : A)
    (n q D r k s a b l v : Nat) (hN : n=q*D) (_hq : 0<q) (hn : 0<n)
    (hx : x^(10*n)=1) (ha : a=(4*n*k+l)%(10*n)) (hb : b=v%(10*n))
    (haR : a%q=r) (hbR : b%q=r)
    (hAff : a/q=(b/q+(2*D)*(2+s)*k)%(10*D)) :
    x^l=x^v*(x^(2*n*s))^k := by
  let M := 10*D
  let z := x^q
  let c := (2*D)*(2+s)*k
  have hM : q*M=10*n := by unfold M; rw [hN]; grind
  have hZ : z^M=1 := by rw [show z^M=x^(q*M) by exact pow_power x q M,hM,hx]
  have haD : a=r+q*(a/q) := by
    have h := Nat.mod_add_div a q
    rwa [haR,eq_comm] at h
  have hbD : b=r+q*(b/q) := by
    have h := Nat.mod_add_div b q
    rwa [hbR,eq_comm] at h
  have hp (j : Nat) : x^(q*j)=z^j := (pow_power x q j).symm
  have heq : x^a=x^b*x^(q*c) := by
    rw [haD,Semiring.pow_add,hp,hAff,← root_exponent z M (b/q+c) hZ,Semiring.pow_add]
    rw [hp,hbD,Semiring.pow_add,hp]
    grind
  rw [ha,hb,← root_exponent x (10*n) _ hx,← root_exponent x (10*n) _ hx,Semiring.pow_add] at heq
  have hW : q*c=4*n*k+(2*n*s)*k := by unfold c; rw [hN]; grind
  rw [hW,Semiring.pow_add,← pow_power x (2*n*s) k] at heq
  apply root_left_cancel x _ _ (10*n) (4*n*k) (by omega) hx
  calc
    _ = x^v*(x^(4*n*k)*(x^(2*n*s))^k) := heq
    _ = _ := by grind

theorem actual_full_signed_powers {A : Type} [CommRing A] (x : A) (n : Nat) (hn : 0<n)
    (hx : IsExactRoot x (10*n))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (e : Nat→Nat) (he : ∀ k, k<5 → e k≤10*n)
    (hZero : sumR (rawTerms n e) (fun k => x^k)=0)
    (r : Nat) (hr0 : 0<r) (hr : r<n/(n.gcd 3)) (hne : r≠n/(n.gcd 3)-r)
    (hLen : (actualPairs n (n/(n.gcd 3)) r e).length=5) :
    let q := n/(n.gcd 3)
    ∃ s : Nat, (s=0 ∨ s=1 ∨ s=4) ∧ ∀ k,k<5 →
      x^(signedOffset n q r e k)=x^(signedOffset n q r e 0)*(x^(2*n*s))^k := by
  let D := n.gcd 3
  let q := n/D
  let f := actualChoice n q r e
  let ps := actualPairs n q r e
  change r<q at hr
  have hq : 0<q := by omega
  have hD : D=1 ∨ D=3 := gcd_prime_or_one n 3 prime_three
  have hN : n=q*D := (Nat.div_mul_cancel (Nat.gcd_dvd_left n 3)).symm
  have hMul : 10*n=q*(10*D) := by rw [hN]; grind
  have hDiv : q∣n := ⟨D,hN⟩
  have hP := geometric_exponents_signed_profile x n hn hx hInt dom e he hZero r hr0 hr hne
  change ps.length=0 ∨ (ps.length=4 ∧ _) ∨ (ps.length=5 ∧ _) at hP
  have h5 : fullCount (ps.map Prod.fst) ∧ fullCount (ps.map Prod.snd) := by
    rcases hP with h0 | h4 | h5
    · have he : (actualPairs n (n/(n.gcd 3)) r e).length=0 := h0
      omega
    · have he : (actualPairs n (n/(n.gcd 3)) r e).length=4 := h4.1
      omega
    · exact h5.2
  obtain ⟨hX,hGroups⟩ := pentagon_residue_split x n hn hx hInt dom e he hZero
  have hProj := (actualPairs_projection n q r e hq hDiv hr0 hr hne he).1
  have hB (p : Nat×Nat) (hp : p∈ps) : p.1<10*D := by
    have hh : p.1∈normalizedTerms q r (rawTerms n e) :=
      hProj ▸ List.mem_map.mpr ⟨p,hp,rfl⟩
    apply normalizedTerms_bounded q (10*D) r hq (rawTerms n e) _ _ hh
    intro k hk
    rw [← hMul]
    exact rawTerms_bound n hn e k hk
  obtain ⟨s,hs,HA⟩ := full_exponents_affine (x^q) D hD hX hInt dom f hLen
    (actual_mask_reflected n q r D hN hq hr0 hr hD e he) h5.1 h5.2 hB
    (hProj.symm ▸ hGroups r hr)
  refine ⟨s,hs,?_⟩
  intro k hk
  let a := selectedExponent n q r e k
  let b := selectedExponent n q r e 0
  obtain ⟨ha1,ha2⟩ := selectedExponent_info n q r e k (resolved f k) (full_resolved f hLen k hk)
  obtain ⟨hb1,hb2⟩ := selectedExponent_info n q r e 0 (resolved f 0) (full_resolved f hLen 0 (by decide))
  have h0 : b=(signedOffset n q r e 0)%(10*n) := by
    simp [b,selectedExponent]
  apply weighted_affine_unweight x n q D r k s a b _ _ hN hq hn hx.1 rfl h0 ha1 hb1
  rw [ha2,hb2]
  exact HA k hk


def unweightedSum {A : Type} [CommRing A] (x : A) (n : Nat) (e : Nat→Nat) : A :=
  sumR (List.range 5) (fun k => x^(e k)+x^(10*n-e k))

theorem signed_offset_eq_e_or_other (n q r : Nat) (e : Nat→Nat) (k : Nat) :
    signedOffset n q r e k=e k ∨ signedOffset n q r e k=10*n-e k := by
  unfold signedOffset
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem all_full_constant_or_mean_zero {A : Type} [CommRing A] (x : A) (n : Nat) (hn : 0<n)
    (hx : IsExactRoot x (10*n))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (e : Nat→Nat) (he : ∀ k, k<5 → 0<e k ∧ e k<5*n)
    (hZero : sumR (rawTerms n e) (fun k => x^k)=0)
    (r : Nat) (hr0 : 0<r) (hr : r<n/(n.gcd 3)) (hne : r≠n/(n.gcd 3)-r)
    (hLen : (actualPairs n (n/(n.gcd 3)) r e).length=5) :
    (∀ k,k<5 → e k=e 0) ∨ unweightedSum x n e=0 := by
  let q := n/(n.gcd 3)
  let N := 10*n
  let es := signedOffset n q r e
  obtain ⟨s,hs,HA⟩ := actual_full_signed_powers x n hn hx hInt dom e
    (fun k hk => by have := (he k hk).2; omega) hZero r hr0 hr hne hLen
  have hb (k : Nat) (hk : k<5) : es k<N := by
    have Hb := he k hk
    rcases signed_offset_eq_e_or_other n q r e k with h | h
    · change es k=e k at h
      rw [h]; omega
    · change es k=N-e k at h
      rw [h]; omega
  by_cases hs0 : s=0
  · left
    intro k hk
    have h := HA k hk
    rw [hs0,Nat.mul_zero,Semiring.pow_zero,Semiring.one_pow,Semiring.mul_one] at h
    have equal := exact_root_power_injective x N (es k) (es 0) (by omega) hx
      (hb k hk) (hb 0 (by decide)) h
    have h1 := he k hk
    have h2 := he 0 (by decide)
    change es k=es 0 at equal
    have he1 : es k=e k ∨ es k=N-e k := signed_offset_eq_e_or_other n q r e k
    have he2 : es 0=e 0 ∨ es 0=N-e 0 := signed_offset_eq_e_or_other n q r e 0
    rcases he1 with H | H <;> rcases he2 with H' | H' <;> rw [H,H'] at equal <;> omega
  · right
    let y := x^(2*n*s)
    have hm : (2*n)*5=10*n := by omega
    have hg := root_power_block x (2*n) 5 (by omega) (hm.symm ▸ hx)
    have hc : Nat.Coprime s 5 := by
      rcases hs with h | h | h
      · exact False.elim (hs0 h)
      · subst s; decide
      · subst s; decide
    have hy : IsExactRoot y 5 := by
      rw [show y=(x^(2*n))^s by exact (pow_power x (2*n) s).symm]
      exact coprime_power_exact _ _ _ (by decide) (by omega) hc hg
    have hz : sumR (List.range 5) (fun k => x^(es k))=0 := by
      have hAt (k : Nat) (hk : k∈List.range 5) : x^(es k)=x^(es 0)*y^k :=
        HA k (List.mem_range.mp hk)
      have hGeom := geometric_root_zero y 5 hy.1 (by
        intro h
        exact hy.2 1 (by decide) (by decide) (by simpa only [Semiring.pow_one] using h)) dom
      rw [sumR_congr _ _ _ hAt,sumR_mul,hGeom,Semiring.mul_zero]
    let terms := (List.range 5).map es
    have bn (j : Nat) (hj : j∈terms) : j<N := by
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
      exact hb k (List.mem_range.mp hk)
    have ht : sumR terms (fun k => x^k)=0 := by
      change sumR ((List.range 5).map es) (fun k => x^k)=0
      rw [sumR_map]
      exact hz
    have hUpper := coefficientsOf_upper terms N bn
    have hPoly : ZeroAt x (coefficientsOf terms) := ⟨N,hUpper,(horner_coefficientsOf x terms N bn).trans ht⟩
    have hCo : Nat.Coprime (N-1) N := by
      change Nat.gcd (N-1) N=1
      conv => lhs; arg 2; rw [show N=1+(N-1) by omega]
      rw [show 1+(N-1)=1+1*(N-1) by omega,Nat.gcd_add_mul_right_right,Nat.gcd_one_right]
    have hTrans := coprime_root_transfer x N (by omega) hx.1 hInt dom (N-1) (by omega) hCo _ hPoly
    have hBoth := zeroAt_bound (x^(N-1)) (coefficientsOf terms) N hUpper hTrans
    rw [horner_coefficientsOf _ _ _ bn] at hBoth
    have hv : sumR (List.range 5) (fun k => x^(N-es k))=0 := by
      rw [show terms=(List.range 5).map es by rfl,sumR_map] at hBoth
      have eP (k : Nat) (hk : k∈List.range 5) : x^(N-es k)=(x^(N-1))^(es k) :=
        (EvenSemanticLink.root_inverse_power x N _ (by omega) (Nat.le_of_lt (hb k (List.mem_range.mp hk))) hx.1).symm
      rw [sumR_congr _ _ _ eP]
      exact hBoth
    have hEq (k : Nat) (hk : k∈List.range 5) :
        x^(e k)+x^(N-e k)=x^(es k)+x^(N-es k) := by
      have hB := (he k (List.mem_range.mp hk)).2
      rcases signed_offset_eq_e_or_other n q r e k with h | h
      · change es k=e k at h
        rw [h]
      · change es k=N-e k at h
        rw [h,show N-(N-e k)=e k by omega]
        grind
    unfold unweightedSum
    change sumR (List.range 5) (fun k => x^(e k)+x^(N-e k))=0
    rw [sumR_congr _ _ _ hEq,sumR_add,hz,hv]
    grind

end A401089.FullPhaseAssembly
