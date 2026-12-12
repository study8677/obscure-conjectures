import NonSelfResidues
import FiveBucketProfile
import FiveBucketAlgebra

namespace A401089.SignedPairAssembly
open Lean.Grind PentagonResidues TreeReduction NonSelfResidues FiveBucketProfile FiveBucketAlgebra
open PrimitivePolynomial PolynomialFrobenius RootCharacterSum GenericGram
attribute [local instance] Ring.intCast Semiring.natCast

def choosePair (q r a b : Nat) : Option (Nat×Nat) :=
  if a%q=r then some (a/q,b/q)
  else if b%q=r then some (b/q,a/q)
  else none

def orientedList (q r : Nat) (P : Nat → Nat×Nat) (ks : List Nat) : List (Nat×Nat) :=
  ks.filterMap (fun k => choosePair q r (P k).1 (P k).2)

theorem no_both (a b q r : Nat) (hq : 0<q) (hr0 : 0<r) (hr : r<q)
    (hne : r≠q-r) (hop : (a+b)%q=0) :
    ¬(a%q=r ∧ b%q=r) := by
  rintro ⟨ha,hb⟩
  exact hne (hb.symm.trans (residue_partner a b q r hq hr0 hr hop ha))

theorem residue_other_iff (a b q r : Nat) (hq : 0<q) (hr0 : 0<r) (hr : r<q)
    (hop : (a+b)%q=0) : (a%q=r ↔ b%q=q-r) ∧ (b%q=r ↔ a%q=q-r) := by
  have hs : 0<q-r := by omega
  have hsq : q-r<q := by omega
  have hn : q-(q-r)=r := by omega
  have hop' : (b+a)%q=0 := by rwa [Nat.add_comm]
  exact ⟨⟨residue_partner a b q r hq hr0 hr hop,fun hb =>
    (residue_partner b a q (q-r) hq hs hsq hop' hb).trans hn⟩,
    ⟨residue_partner b a q r hq hr0 hr hop',fun ha =>
    (residue_partner a b q (q-r) hq hs hsq hop ha).trans hn⟩⟩

theorem orientedList_projections (q r : Nat) (P : Nat → Nat×Nat) (ks : List Nat)
    (hq : 0<q) (hr0 : 0<r) (hr : r<q) (hne : r≠q-r)
    (h : ∀ k∈ks, ((P k).1+(P k).2)%q=0) :
    (orientedList q r P ks).map Prod.fst=normalizedTerms q r (pairedTerms (ks.map P)) ∧
      (orientedList q r P ks).map Prod.snd=normalizedTerms q (q-r) (pairedTerms (ks.map P)) := by
  induction ks with
  | nil => exact ⟨rfl,rfl⟩
  | cons k ks ih =>
    have hK := h k List.mem_cons_self
    obtain ⟨hA,hB⟩ := residue_other_iff (P k).1 (P k).2 q r hq hr0 hr hK
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have H : pairedTerms ((k::ks).map P) =
        (P k).1::(P k).2::pairedTerms (ks.map P) := rfl
    have F : orientedList q r P (k::ks) =
        match choosePair q r (P k).1 (P k).2 with
        | none => orientedList q r P ks
        | some t => t::orientedList q r P ks := by unfold orientedList; rw [List.filterMap_cons]; cases choosePair q r (P k).1 (P k).2 <;> rfl
    rw [H,F]
    by_cases a : (P k).1%q=r
    · simp [choosePair,normalizedTerms,a,hA.mp a,hne,Ne.symm hne,ht.1,ht.2]
    · by_cases b : (P k).2%q=r
      · simp [choosePair,normalizedTerms,b,hB.mp b,hne,Ne.symm hne,ht.1,ht.2]
      · have a' : (P k).1%q≠q-r := fun he => b (hB.mpr he)
        have b' : (P k).2%q≠q-r := fun he => a (hA.mpr he)
        simp [choosePair,normalizedTerms,a,b,a',b',ht.1,ht.2]

theorem choosePair_some (q r a b : Nat) (p : Nat×Nat) (h : choosePair q r a b=some p) :
    (a%q=r ∧ p=(a/q,b/q)) ∨ (b%q=r ∧ p=(b/q,a/q)) := by
  unfold choosePair at h
  split at h
  · exact Or.inl ⟨by assumption,(Option.some.inj h).symm⟩
  · split at h
    · exact Or.inr ⟨by assumption,(Option.some.inj h).symm⟩
    · contradiction

def actualPairs (n q r : Nat) (e : Nat→Nat) : List (Nat×Nat) :=
  orientedList q r (fun k => (plusExp n e k,minusExp n e k)) (List.range 5)

def actualChoice (n q r : Nat) (e : Nat→Nat) (k : Nat) : Option (Nat×Nat) :=
  choosePair q r (plusExp n e k) (minusExp n e k)

theorem actualPairs_projection (n q r : Nat) (e : Nat→Nat) (hq : 0<q) (hdiv : q∣n)
    (hr0 : 0<r) (hr : r<q) (hne : r≠q-r) (he : ∀ k, k<5 → e k≤10*n) :
    (actualPairs n q r e).map Prod.fst=normalizedTerms q r (rawTerms n e) ∧
      (actualPairs n q r e).map Prod.snd=normalizedTerms q (q-r) (rawTerms n e) :=
  orientedList_projections q r _ _ hq hr0 hr hne (fun k hk =>
    pair_opposite n q hdiv e k (he k (List.mem_range.mp hk)))

theorem actual_choice_phases (n q r D k : Nat) (hN : n=q*D) (hq : 0<q)
    (hr0 : 0<r) (hr : r<q) (hD : D=1 ∨ D=3) (e : Nat→Nat) (he : e k≤10*n)
    (p : Nat×Nat) (hp : actualChoice n q r e k=some p) :
    (p.1+p.2)%(2*D)=2*D-1 ∧
      rightLabel D p.2=(20+4*k-leftLabel D p.1)%5 := by
  have hDiv : q∣n := ⟨D,hN⟩
  have hOP := pair_opposite n q hDiv e k he
  have hRv : (minusExp n e k+plusExp n e k)%q=0 := by rwa [Nat.add_comm]
  rcases choosePair_some _ _ _ _ p hp with ⟨ha,rfl⟩ | ⟨hb,rfl⟩
  · have hb' := residue_partner _ _ q r hq hr0 hr hOP ha
    have h := signed_pentagon_exponents n q r D k hN hq hr0 hr hD e he _ _
      (Or.inl ⟨rfl,rfl⟩) ha hb'
    exact ⟨h.1,right_from_left_label D _ _ k h.2⟩
  · have ha' := residue_partner _ _ q r hq hr0 hr hRv hb
    have h := signed_pentagon_exponents n q r D k hN hq hr0 hr hD e he _ _
      (Or.inr ⟨rfl,rfl⟩) hb ha'
    exact ⟨h.1,right_from_left_label D _ _ k h.2⟩


def code (f : Nat×Nat → Nat) : Option (Nat×Nat) → Nat
  | none => 5
  | some p => f p

theorem mask_count (fs : Nat → Option (Nat×Nat)) (f : Nat×Nat → Nat)
    (ks : List Nat) (j : Nat) (hj : j<5) :
    (ks.map (fun k => code f (fs k))).count j=(List.map f (ks.filterMap fs)).count j := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases he : fs k with
    | none =>
      have hC : code f none=5 := rfl
      simp [hC,he,ih,show 5≠j by omega]
    | some p =>
      have hC : code f (some p)=f p := rfl
      simp [hC,he,List.count_cons,ih]

theorem mask_size (fs : Nat → Option (Nat×Nat)) (f : Nat×Nat → Nat)
    (ks : List Nat) (hF : ∀ p, f p<5) :
    (ks.map (fun k => code f (fs k))).count 5+(ks.filterMap fs).length=ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases he : fs k with
    | none =>
      have hC : code f none=5 := rfl
      simp [hC,he]
      omega
    | some p =>
      have h := hF p
      have hC : code f (some p)=f p := rfl
      simp [hC,he,show f p≠5 by omega]
      omega

def leftMask (D : Nat) (f : Nat → Option (Nat×Nat)) : List Nat :=
  (List.range 5).map (fun k => code (fun p => leftLabel D p.1) (f k))

def rightMask (D : Nat) (f : Nat → Option (Nat×Nat)) : List Nat :=
  (List.range 5).map (fun k => code (fun p => rightLabel D p.2) (f k))

theorem masks_reflected (D : Nat) (f : Nat → Option (Nat×Nat))
    (hf : ∀ k, k<5 → ∀ p, f k=some p → rightLabel D p.2=(20+4*k-leftLabel D p.1)%5) :
    reflected (leftMask D f)=rightMask D f := by
  unfold reflected leftMask rightMask
  rw [List.zipWith_map_right,List.zipWith_self]
  apply List.map_congr_left
  intro k hk
  cases h : f k with
  | none => rfl
  | some p =>
    have hi : leftLabel D p.1<5 := Nat.mod_lt _ (by decide)
    have hP := hf k (List.mem_range.mp hk) p h
    simp [code,hi,hP]

theorem leftMask_profile (D : Nat) (f : Nat → Option (Nat×Nat)) :
    ∃ a b c d e : Fin 6, leftMask D f=labels a b c d e := by
  have h (i : Nat) : code (fun p => leftLabel D p.1) (f i)<6 := by
    cases he : f i with
    | none => exact (by decide : 5<6)
    | some p => exact Nat.lt_trans (Nat.mod_lt _ (by decide : 0<5)) (by decide)
  exact ⟨⟨_,h 0⟩,⟨_,h 1⟩,⟨_,h 2⟩,⟨_,h 3⟩,⟨_,h 4⟩,rfl⟩

theorem left_label_eq_iff (D u i : Nat) (hD : D=1 ∨ D=3) (hi : i<5) :
    leftLabel D u=leftLabel D i ↔ u%5=i := by
  rcases hD with rfl | rfl
  · change (3*u)%5=(3*i)%5 ↔ u%5=i
    omega
  · simp [leftLabel,labelScale,Nat.mod_eq_of_lt hi]

theorem right_label_eq_iff (D u i : Nat) (hD : D=1 ∨ D=3) (hi : i<5) :
    rightLabel D u=rightLabel D i ↔ u%5=i := by
  rcases hD with rfl | rfl
  · change (3*(u+1))%5=(3*(i+1))%5 ↔ u%5=i
    omega
  · simp only [rightLabel,labelScale, show (3:Nat)≠1 by decide,ite_false,Nat.one_mul]
    omega

theorem left_label_surj (D j : Nat) (hD : D=1 ∨ D=3) (hj : j<5) :
    ∃ i, i<5 ∧ leftLabel D i=j := by
  rcases hD with rfl | rfl
  · refine ⟨(2*j)%5,Nat.mod_lt _ (by decide),?_⟩
    change (3*((2*j)%5))%5=j
    omega
  · exact ⟨j,hj,by simp [leftLabel,labelScale,Nat.mod_eq_of_lt hj]⟩

theorem right_label_surj (D j : Nat) (hD : D=1 ∨ D=3) (hj : j<5) :
    ∃ i, i<5 ∧ rightLabel D i=j := by
  rcases hD with rfl | rfl
  · refine ⟨(2*j+4)%5,Nat.mod_lt _ (by decide),?_⟩
    change (3*(((2*j+4)%5)+1))%5=j
    omega
  · refine ⟨(j+4)%5,Nat.mod_lt _ (by decide),?_⟩
    simp only [rightLabel,labelScale,show (3:Nat)≠1 by decide,ite_false,Nat.one_mul]
    omega

theorem count_map_eq {α : Type} (as : List α) (f g : α → Nat) (i j : Nat)
    (h : ∀ a, f a=i ↔ g a=j) :
    (as.map f).count i=(as.map g).count j := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    by_cases ha : f a=i
    · simp [ih,ha,(h a).mp ha]
    · have hb : g a≠j := fun hb => ha ((h a).mpr hb)
      simp [ih,ha,hb]

theorem mask_counts (D : Nat) (f : Nat → Option (Nat×Nat)) (hD : D=1 ∨ D=3)
    (i : Nat) (hi : i<5) :
    (leftMask D f).count (leftLabel D i)=
      ((((List.range 5).filterMap f).map Prod.fst).map (·%5)).count i ∧
    (rightMask D f).count (rightLabel D i)=
      ((((List.range 5).filterMap f).map Prod.snd).map (·%5)).count i := by
  constructor
  · have hb : leftLabel D i<5 := Nat.mod_lt _ (by decide)
    rw [leftMask,mask_count _ _ _ _ hb,List.map_map]
    exact count_map_eq _ _ _ _ _ (fun p => left_label_eq_iff D p.1 i hD hi)
  · have hb : rightLabel D i<5 := Nat.mod_lt _ (by decide)
    rw [rightMask,mask_count _ _ _ _ hb,List.map_map]
    exact count_map_eq _ _ _ _ _ (fun p => right_label_eq_iff D p.2 i hD hi)


theorem actual_mask_reflected (n q r D : Nat) (hN : n=q*D) (hq : 0<q)
    (hr0 : 0<r) (hr : r<q) (hD : D=1 ∨ D=3)
    (e : Nat→Nat) (he : ∀ k, k<5 → e k≤10*n) :
    reflected (leftMask D (actualChoice n q r e))=rightMask D (actualChoice n q r e) := by
  apply masks_reflected
  intro k hk t ht
  exact (actual_choice_phases n q r D k hN hq hr0 hr hD e (he k hk) t ht).2

theorem actual_pair_products (n q r D : Nat) (hN : n=q*D) (hq : 0<q)
    (hr0 : 0<r) (hr : r<q) (hD : D=1 ∨ D=3)
    (e : Nat→Nat) (he : ∀ k, k<5 → e k≤10*n) :
    ∀ t∈actualPairs n q r e, (t.1+t.2)%(2*D)=2*D-1 := by
  intro t ht
  change t∈(List.range 5).filterMap (actualChoice n q r e) at ht
  obtain ⟨k,hk,hT⟩ := List.mem_filterMap.mp ht
  exact (actual_choice_phases n q r D k hN hq hr0 hr hD e (he k (List.mem_range.mp hk)) t hT).1

def fullCount (xs : List Nat) : Prop := ∀ i, i<5 → (xs.map (·%5)).count i=1
def noSingleCount (xs : List Nat) : Prop := ∀ i, i<5 → (xs.map (·%5)).count i≠1
def doubleCount (xs : List Nat) : Prop :=
  ∀ i, i<5 → (xs.map (·%5)).count i=0 ∨ (xs.map (·%5)).count i=2

theorem paired_count_profile (D : Nat) (hD : D=1 ∨ D=3)
    (f : Nat→Option (Nat×Nat))
    (hRef : reflected (leftMask D f)=rightMask D f)
    (hL : fullCount (((List.range 5).filterMap f).map Prod.fst) ∨
      noSingleCount (((List.range 5).filterMap f).map Prod.fst))
    (hR : fullCount (((List.range 5).filterMap f).map Prod.snd) ∨
      noSingleCount (((List.range 5).filterMap f).map Prod.snd)) :
    let ps := (List.range 5).filterMap f
    ps.length=0 ∨
      (ps.length=4 ∧ doubleCount (ps.map Prod.fst) ∧ doubleCount (ps.map Prod.snd)) ∨
      (ps.length=5 ∧ (fullCount (ps.map Prod.fst) ∨ fullCount (ps.map Prod.snd))) := by
  let ps := (List.range 5).filterMap f
  let lx := leftMask D f
  let rx := rightMask D f
  have lC (j : Nat) (hj : j<5) :
      ∃ i, i<5 ∧ lx.count j=((ps.map Prod.fst).map (·%5)).count i := by
    obtain ⟨i,hi,hj'⟩ := left_label_surj D j hD hj
    exact ⟨i,hi,hj' ▸ (mask_counts D f hD i hi).1⟩
  have rC (j : Nat) (hj : j<5) :
      ∃ i, i<5 ∧ rx.count j=((ps.map Prod.snd).map (·%5)).count i := by
    obtain ⟨i,hi,hj'⟩ := right_label_surj D j hD hj
    exact ⟨i,hi,hj' ▸ (mask_counts D f hD i hi).2⟩
  have lGood : good lx=true := (good_iff _).mpr (hL.elim
    (fun h => Or.inl (fun j hj => by obtain ⟨i,hi,he⟩ := lC j hj; rw [he]; exact h i hi))
    (fun h => Or.inr (fun j hj => by obtain ⟨i,hi,he⟩ := lC j hj; rw [he]; exact h i hi)))
  have rGood : good rx=true := (good_iff _).mpr (hR.elim
    (fun h => Or.inl (fun j hj => by obtain ⟨i,hi,he⟩ := rC j hj; rw [he]; exact h i hi))
    (fun h => Or.inr (fun j hj => by obtain ⟨i,hi,he⟩ := rC j hj; rw [he]; exact h i hi)))
  obtain ⟨a,b,c,d,e,hEq⟩ := leftMask_profile D f
  have hEqR : reflected (labels a b c d e)=rx := by
    rw [← hEq,hRef]
  have hS : size lx=ps.length := by
    have h := mask_size f (fun p => leftLabel D p.1) (List.range 5)
      (fun p => Nat.mod_lt _ (by decide))
    rw [List.length_range] at h
    change lx.count 5+ps.length=5 at h
    unfold size
    omega
  have h := profile_consequence a b c d e (hEq ▸ lGood) (hEqR.symm ▸ rGood)
  dsimp only at h
  rw [← hEq,hRef,hS] at h
  · rcases h with hz | h4 | h5
    · exact Or.inl hz
    · right; left
      refine ⟨h4.1,?_,?_⟩
      · intro i hi
        have hb : leftLabel D i<5 := Nat.mod_lt _ (by decide)
        rw [← (mask_counts D f hD i hi).1]
        exact h4.2.1 _ hb
      · intro i hi
        have hb : rightLabel D i<5 := Nat.mod_lt _ (by decide)
        rw [← (mask_counts D f hD i hi).2]
        exact h4.2.2 _ hb
    · right; right
      refine ⟨h5.1,?_⟩
      rcases h5.2 with hA | hB
      · left; intro i hi
        rw [← (mask_counts D f hD i hi).1]
        exact hA _ (Nat.mod_lt _ (by decide))
      · right; intro i hi
        rw [← (mask_counts D f hD i hi).2]
        exact hB _ (Nat.mod_lt _ (by decide))

theorem paired_count_profile_exact {A : Type} [CommRing A]
    (x : A) (D : Nat) (hD : D=1 ∨ D=3) (hx : IsExactRoot x (10*D))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Nat→Option (Nat×Nat)) (hRef : reflected (leftMask D f)=rightMask D f)
    (hPair : ∀ t∈(List.range 5).filterMap f, (t.1+t.2)%(2*D)=2*D-1)
    (hB : ∀ t∈(List.range 5).filterMap f, t.1<10*D ∧ t.2<10*D)
    (hL : sumR (((List.range 5).filterMap f).map Prod.fst) (fun k => x^k)=0)
    (hR : sumR (((List.range 5).filterMap f).map Prod.snd) (fun k => x^k)=0) :
    let ps := (List.range 5).filterMap f
    ps.length=0 ∨
      (ps.length=4 ∧ doubleCount (ps.map Prod.fst) ∧ doubleCount (ps.map Prod.snd)) ∨
      (ps.length=5 ∧ fullCount (ps.map Prod.fst) ∧ fullCount (ps.map Prod.snd)) := by
  let ps := (List.range 5).filterMap f
  let a := ps.map Prod.fst
  let b := ps.map Prod.snd
  let m := 2*D
  let z := x^5
  have hM : 1<m := by omega
  have hMul : 5*m=10*D := by unfold m; omega
  have hX : IsExactRoot x (5*m) := hMul.symm ▸ hx
  have hZ : IsExactRoot z m := root_power_block x 5 m (by decide) hX
  have hC : Nat.Coprime 5 m := by rcases hD with rfl | rfl <;> decide
  obtain ⟨T⟩ := factorTree_exists m hM
  have hAB (i : Nat) (hi : i∈a) : i<5*m := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
    rw [hMul]; exact (hB t ht).1
  have hBB (i : Nat) (hi : i∈b) : i<5*m := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
    rw [hMul]; exact (hB t ht).2
  have hShort := List.length_filterMap_le f (List.range 5)
  have hLenA : a.length≤5 := by simpa [a,ps] using hShort
  have hLenB : b.length≤5 := by simpa [b,ps] using hShort
  have hLA := five_bucket_shape x z m T hM hC hX hZ hInt dom a hAB hL hLenA
  have hLB := five_bucket_shape x z m T hM hC hX hZ hInt dom b hBB hR hLenB
  rcases paired_count_profile D hD f hRef hLA hLB with h0 | h4 | h5
  · exact Or.inl h0
  · exact Or.inr (Or.inl h4)
  · right; right
    have hzA := prime_axis_bucket_sums_equal x z 5 m prime_five T hM hC hX hZ hInt dom a hAB hL
    have hzB := prime_axis_bucket_sums_equal x z 5 m prime_five T hM hC hX hZ hInt dom b hBB hR
    have hRem : (m-1)%m=m-1 := Nat.mod_eq_of_lt (by omega)
    have hP (t : Nat×Nat) (ht : t∈ps) : (t.1+t.2)%m=(m-1)%m := by
      rw [hRem]; exact hPair t ht
    refine ⟨h5.1,?_⟩
    rcases h5.2 with hA | hB'
    · exact ⟨hA,five_pair_full_propagates z m (m-1) (by omega) hZ.1 hInt ps h5.1 hP hA hzA hzB⟩
    · refine ⟨?_,hB'⟩
      let ts := ps.map (fun t => (t.2,t.1))
      have ht (t : Nat×Nat) (h : t∈ts) : (t.1+t.2)%m=(m-1)%m := by
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
        rw [Nat.add_comm]; exact hP u hu
      have ta : ts.map Prod.fst=b := by simp [ts,b,List.map_map,Function.comp_def]
      have tb : ts.map Prod.snd=a := by simp [ts,a,List.map_map,Function.comp_def]
      have hLen : ts.length=5 := by simpa [ts] using h5.1
      have out := five_pair_full_propagates z m (m-1) (by omega) hZ.1 hInt ts hLen ht
        (ta.symm ▸ hB') (ta.symm ▸ hzB) (tb.symm ▸ hzA)
      rw [tb] at out
      exact out


theorem actual_signed_profile {A : Type} [CommRing A]
    (x : A) (n q r D : Nat) (hN : n=q*D) (hq : 0<q)
    (hr0 : 0<r) (hr : r<q) (hne : r≠q-r) (hD : D=1 ∨ D=3)
    (hx : IsExactRoot x (10*D))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (e : Nat→Nat) (he : ∀ k, k<5 → e k≤10*n)
    (hL : sumR (normalizedTerms q r (rawTerms n e)) (fun k => x^k)=0)
    (hR : sumR (normalizedTerms q (q-r) (rawTerms n e)) (fun k => x^k)=0) :
    let ps := actualPairs n q r e
    ps.length=0 ∨
      (ps.length=4 ∧ doubleCount (ps.map Prod.fst) ∧ doubleCount (ps.map Prod.snd)) ∨
      (ps.length=5 ∧ fullCount (ps.map Prod.fst) ∧ fullCount (ps.map Prod.snd)) := by
  have hN' : 10*n=q*(10*D) := by rw [hN]; grind
  have hn : 0<n := by rw [hN]; exact Nat.mul_pos hq (by omega)
  have hA := actualPairs_projection n q r e hq ⟨D,hN⟩ hr0 hr hne he
  have hb (k : Nat) (hk : k∈rawTerms n e) : k<q*(10*D) := by
    rw [← hN']
    exact rawTerms_bound n hn e k hk
  let f := actualChoice n q r e
  let ps := actualPairs n q r e
  have hB (p : Nat×Nat) (hp : p∈ps) : p.1<10*D ∧ p.2<10*D := by
    have h1 : p.1∈normalizedTerms q r (rawTerms n e) :=
      hA.1 ▸ List.mem_map.mpr ⟨p,hp,rfl⟩
    have h2 : p.2∈normalizedTerms q (q-r) (rawTerms n e) :=
      hA.2 ▸ List.mem_map.mpr ⟨p,hp,rfl⟩
    exact ⟨normalizedTerms_bounded _ _ _ hq _ hb _ h1,
      normalizedTerms_bounded _ _ _ hq _ hb _ h2⟩
  exact paired_count_profile_exact x D hD hx hInt dom f
    (actual_mask_reflected n q r D hN hq hr0 hr hD e he)
    (actual_pair_products n q r D hN hq hr0 hr hD e he) hB
    (hA.1.symm ▸ hL) (hA.2.symm ▸ hR)

theorem geometric_exponents_signed_profile {A : Type} [CommRing A]
    (x : A) (n : Nat) (hn : 0<n) (hx : IsExactRoot x (10*n))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (e : Nat→Nat) (he : ∀ k, k<5 → e k≤10*n)
    (hz : sumR (rawTerms n e) (fun k => x^k)=0) (r : Nat)
    (hr0 : 0<r) (hr : r<n/(n.gcd 3)) (hne : r≠n/(n.gcd 3)-r) :
    let q := n/(n.gcd 3)
    let ps := actualPairs n q r e
    ps.length=0 ∨
      (ps.length=4 ∧ doubleCount (ps.map Prod.fst) ∧ doubleCount (ps.map Prod.snd)) ∨
      (ps.length=5 ∧ fullCount (ps.map Prod.fst) ∧ fullCount (ps.map Prod.snd)) := by
  let D := n.gcd 3
  let q := n/D
  have hD : D=1 ∨ D=3 := gcd_prime_or_one n 3 prime_three
  have hN : n=q*D := (Nat.div_mul_cancel (Nat.gcd_dvd_left n 3)).symm
  change r<q at hr
  have hq : 0<q := by omega
  have hRq : q-r<q := Nat.sub_lt hq hr0
  obtain ⟨hX,hV⟩ := pentagon_residue_split x n hn hx hInt dom e he hz
  exact actual_signed_profile (x^q) n q r D hN hq hr0 hr hne hD hX hInt dom e he
    (hV r hr) (hV (q-r) hRq)

end A401089.SignedPairAssembly
