import RootCharacterSum

namespace A401089.CRTCharacter
open Lean.Grind PrimitivePolynomial PolynomialFrobenius RootCharacterSum
attribute [local instance] Semiring.natCast Ring.intCast

def merge (m n i j : Nat) : Nat := (n*i+m*j)%(m*n)

theorem merge_mod_left (m n i j : Nat) : merge m n i j % m = n*i % m := by
  unfold merge
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m n),Nat.add_mul_mod_self_left]

theorem merge_mod_right (m n i j : Nat) : merge m n i j % n = m*j % n := by
  unfold merge
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left n m),Nat.add_comm,Nat.add_mul_mod_self_left]

theorem mul_mod_cancel (a m i j : Nat) (ha : 0<a) (hm : 1<m) (hc : Nat.Coprime a m)
    (hi : i<m) (hj : j<m) (eq : a*i%m=a*j%m) : i=j := by
  obtain ⟨b,k,_,_,hb⟩ := nat_coprime_inverse a m ha hm hc
  have h := congrArg (fun v => b*v%m) eq
  simp only [Nat.mul_mod_mod] at h
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm b a,hb] at h
  have hx (v : Nat) : (1+m*k)*v%m=v%m := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  rw [hx,hx,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at h
  exact h

theorem merge_injective (m n : Nat) (hm : 1<m) (hn : 1<n) (hc : Nat.Coprime m n)
    {i i' j j' : Nat} (hi : i<m) (hi' : i'<m) (hj : j<n) (hj' : j'<n)
    (h : merge m n i j=merge m n i' j') : i=i' ∧ j=j' := by
  have a := congrArg (fun z => z%m) h
  have b := congrArg (fun z => z%n) h
  simp only [merge_mod_left] at a
  simp only [merge_mod_right] at b
  exact ⟨mul_mod_cancel n m i i' (by omega) hm hc.symm hi hi' a,
    mul_mod_cancel m n j j' (by omega) hn hc hj hj' b⟩

def mergedList (m n : Nat) : List Nat :=
  (List.range m).flatMap fun i => (List.range n).map (merge m n i)

theorem mergedList_length (m n : Nat) : (mergedList m n).length=m*n := by
  unfold mergedList
  have len (li : List Nat) :
      (li.flatMap fun i => (List.range n).map (merge m n i)).length = li.length*n := by
    induction li with
    | nil => simp
    | cons i t ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,List.length_cons,
        Nat.add_mul,Nat.one_mul,Nat.add_comm]
  rw [len,List.length_range]

theorem mergedList_subset (m n : Nat) (hm : 0<m) (hn : 0<n) :
    mergedList m n ⊆ List.range (m*n) := by
  intro v hv
  obtain ⟨i,_,hh⟩ := List.mem_flatMap.mp hv
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hh
  exact List.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hm hn))

theorem mergedList_nodup (m n : Nat) (hm : 1<m) (hn : 1<n) (hc : Nat.Coprime m n) :
    (mergedList m n).Nodup := by
  unfold mergedList List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro i hi
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro j j' hj hj' hne he
    exact hne (merge_injective m n hm hn hc (List.mem_range.mp hi) (List.mem_range.mp hi)
      (List.mem_range.mp hj) (List.mem_range.mp hj') he).2
  · apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i i' hi hi' hne a ha b hb eq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j',hj',rfl⟩ := List.mem_map.mp hb
    exact hne (merge_injective m n hm hn hc (List.mem_range.mp hi) (List.mem_range.mp hi')
      (List.mem_range.mp hj) (List.mem_range.mp hj') eq).1

theorem mergedList_perm (m n : Nat) (hm : 1<m) (hn : 1<n) (hc : Nat.Coprime m n) :
    (mergedList m n).Perm (List.range (m*n)) := by
  have hN := mergedList_nodup m n hm hn hc
  have hsub := mergedList_subset m n (by omega) (by omega)
  apply (List.perm_ext_iff_of_nodup hN List.nodup_range).mpr
  intro v
  constructor
  · exact fun h => hsub h
  · intro hv
    by_cases h : v∈mergedList m n
    · exact h
    · have hn' : (v::mergedList m n).Nodup := List.nodup_cons.mpr ⟨h,hN⟩
      have hs : v::mergedList m n ⊆ List.range (m*n) := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hv
        · exact hsub ha
      have hlen := hn'.length_le_of_subset hs
      rw [List.length_cons,mergedList_length,List.length_range] at hlen
      omega

theorem coprime_reduce (a m : Nat) : Nat.Coprime (a%m) m ↔ Nat.Coprime a m := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec m a,Nat.gcd_comm m a]

theorem merge_unit_iff (m n i j : Nat) (hc : Nat.Coprime m n) :
    Nat.Coprime (merge m n i j) (m*n) ↔ Nat.Coprime i m ∧ Nat.Coprime j n := by
  have hl : Nat.Coprime (merge m n i j) m ↔ Nat.Coprime i m := by
    rw [← coprime_reduce,merge_mod_left,coprime_reduce,Nat.coprime_mul_iff_left]
    exact ⟨And.right,fun h => ⟨hc.symm,h⟩⟩
  have hr : Nat.Coprime (merge m n i j) n ↔ Nat.Coprime j n := by
    rw [← coprime_reduce,merge_mod_right,coprime_reduce,Nat.coprime_mul_iff_left]
    exact ⟨And.right,fun h => ⟨hc,h⟩⟩
  rw [Nat.coprime_mul_iff_right,hl,hr]



theorem residue_pair (m n i j : Nat) (hm : 1<m) (hn : 1<n)
    (hc : Nat.Coprime m n) (hi : i<m) (hj : j<n) :
    ∃ k : Nat, k<m*n ∧ k%m=i ∧ k%n=j := by
  obtain ⟨u,s,_,_,hu⟩ := nat_coprime_inverse n m (by omega) hm hc.symm
  obtain ⟨v,t,_,_,hv⟩ := nat_coprime_inverse m n (by omega) hn hc
  let k := merge m n ((u*i)%m) ((v*j)%n)
  refine ⟨k,Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)),?_,?_⟩
  · unfold k
    rw [merge_mod_left,Nat.mul_mod_mod,← Nat.mul_assoc,hu,Nat.add_mul,Nat.one_mul,
      Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  · unfold k
    rw [merge_mod_right,Nat.mul_mod_mod,← Nat.mul_assoc,hv,Nat.add_mul,Nat.one_mul,
      Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]

theorem residue_pair_unique (m n k l : Nat) (hm : 1<m) (hn : 1<n)
    (hc : Nat.Coprime m n) (hk : k<m*n) (hl : l<m*n)
    (hL : k%m=l%m) (hR : k%n=l%n) : k=l := by
  have mp := mergedList_perm m n hm hn hc
  obtain ⟨i,hi,hi'⟩ := List.mem_flatMap.mp (mp.symm.subset (List.mem_range.mpr hk))
  obtain ⟨j,hj,hk'⟩ := List.mem_map.mp hi'
  obtain ⟨r,hr,hr'⟩ := List.mem_flatMap.mp (mp.symm.subset (List.mem_range.mpr hl))
  obtain ⟨s,hs,hl'⟩ := List.mem_map.mp hr'
  rw [← hk',← hl',merge_mod_left,merge_mod_left] at hL
  rw [← hk',← hl',merge_mod_right,merge_mod_right] at hR
  have e1 := mul_mod_cancel n m i r (by omega) hm hc.symm
    (List.mem_range.mp hi) (List.mem_range.mp hr) hL
  have e2 := mul_mod_cancel m n j s (by omega) hn hc
    (List.mem_range.mp hj) (List.mem_range.mp hs) hR
  rw [← hk',← hl',e1,e2]

theorem mod_offset_reduce (M m i j : Nat) (hm : 0<m) (hj : j≤M) (hD : m∣M) :
    (i+(M-j))%m = (i%m+(m-j%m))%m := by
  have h0 : ((i+(M-j):Nat):Int)=(i:Int)+(M:Int)-(j:Int) := by omega
  have h1 : ((i%m+(m-j%m):Nat):Int)=((i%m:Nat):Int)+(m:Int)-((j%m:Nat):Int) := by
    have hn := Nat.mod_lt j hm
    omega
  have hEq : ((i+(M-j):Nat):Int)%(m:Int)=((i%m+(m-j%m):Nat):Int)%(m:Int) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.dvd_iff_emod_eq_zero,h0,h1]
    have hi : ((i%m:Nat):Int)+(m:Int)*(i/m:Nat)=(i:Int) := by
      exact_mod_cast Nat.mod_add_div i m
    have hj : ((j%m:Nat):Int)+(m:Int)*(j/m:Nat)=(j:Int) := by
      exact_mod_cast Nat.mod_add_div j m
    obtain ⟨q,hq⟩ := hD
    have hq' : (M:Int)=(m:Int)*(q:Int) := by exact_mod_cast hq
    refine ⟨(i/m:Nat)+(q:Int)-(j/m:Nat)-1,?_⟩
    grind
  exact_mod_cast hEq


noncomputable def ordinaryMerge (m n : Nat) (hm : 1<m) (hn : 1<n)
    (hc : Nat.Coprime m n) (i j : Nat) : Nat :=
  Classical.choose (residue_pair m n (i%m) (j%n) hm hn hc
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)))

theorem ordinaryMerge_spec (m n : Nat) (hm : 1<m) (hn : 1<n)
    (hc : Nat.Coprime m n) (i j : Nat) :
    let k := ordinaryMerge m n hm hn hc i j
    k<m*n ∧ k%m=i%m ∧ k%n=j%n :=
  Classical.choose_spec (residue_pair m n (i%m) (j%n) hm hn hc
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)))

theorem ordinaryMerge_perm (m n : Nat) (hm : 1<m) (hn : 1<n)
    (hc : Nat.Coprime m n) :
    ((List.range m).flatMap (fun i => (List.range n).map (ordinaryMerge m n hm hn hc i))).Perm
      (List.range (m*n)) := by
  let K := ordinaryMerge m n hm hn hc
  have inj (i i' j j' : Nat) (hi : i<m) (hi' : i'<m) (hj : j<n) (hj' : j'<n)
      (h : K i j=K i' j') : i=i' ∧ j=j' := by
    have hs := ordinaryMerge_spec m n hm hn hc i j
    have ht := ordinaryMerge_spec m n hm hn hc i' j'
    change K i j<m*n ∧ K i j%m=i%m ∧ K i j%n=j%n at hs
    change K i' j'<m*n ∧ K i' j'%m=i'%m ∧ K i' j'%n=j'%n at ht
    rw [h] at hs
    have hh := hs.2.1.symm.trans ht.2.1
    have hh' := hs.2.2.symm.trans ht.2.2
    rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hi'] at hh
    rw [Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hj'] at hh'
    exact ⟨hh,hh'⟩
  have hN : ((List.range m).flatMap (fun i => (List.range n).map (K i))).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_flatMap]
    constructor
    · intro i hi
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro j j' hj hj' hne hh
      exact hne (inj i i j j' (List.mem_range.mp hi) (List.mem_range.mp hi)
        (List.mem_range.mp hj) (List.mem_range.mp hj') hh).2
    · apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i i' hi hi' hne a ha b hb hh
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j',hj',rfl⟩ := List.mem_map.mp hb
      exact hne (inj i i' j j' (List.mem_range.mp hi) (List.mem_range.mp hi')
        (List.mem_range.mp hj) (List.mem_range.mp hj') hh).1
  apply (List.perm_ext_iff_of_nodup hN List.nodup_range).mpr
  intro k
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (ordinaryMerge_spec m n hm hn hc i j).1
  · intro hk
    have ik := Nat.mod_lt k (by omega : 0<m)
    have jk := Nat.mod_lt k (by omega : 0<n)
    have hK := ordinaryMerge_spec m n hm hn hc (k%m) (k%n)
    have he : K (k%m) (k%n)=k := by
      apply residue_pair_unique m n _ _ hm hn hc hK.1 (List.mem_range.mp hk)
      · simpa [Nat.mod_eq_of_lt ik] using hK.2.1
      · simpa [Nat.mod_eq_of_lt jk] using hK.2.2
    exact List.mem_flatMap.mpr ⟨k%m,List.mem_range.mpr ik,
      List.mem_map.mpr ⟨k%n,List.mem_range.mpr jk,he⟩⟩

section Fourier
variable {A : Type} [CommRing A]

theorem sumR_flatMap (xi yi : List Nat) (g : Nat → Nat → Nat) (f : Nat → A) :
    sumR (xi.flatMap fun i => yi.map (g i)) f =
      sumR xi (fun i => sumR yi (fun j => f (g i j))) := by
  induction xi with
  | nil => rfl
  | cons i xi ih =>
    rw [List.flatMap_cons,sumR_append,sumR_map,ih]
    rfl

theorem sumR_filtered (xs : List Nat) (b : Nat → Bool) (f : Nat → A) :
    sumR (xs.filter b) f=sumR xs (fun i => if b i then f i else 0) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.filter_cons]
    change sumR (if b i then i::List.filter b xs else List.filter b xs) f=
      (if b i then f i else 0)+sumR xs (fun j => if b j then f j else 0)
    cases h : b i
    · rw [← ih]
      change sumR (xs.filter b) f=0+sumR (xs.filter b) f
      grind
    · rw [← ih]
      rfl

theorem merge_exponent (x : A) (m n d i j : Nat) (hx : x^(m*n)=1) :
    x^(d*merge m n i j) = (x^n)^(d*i)*(x^m)^(d*j) := by
  have h₀ : x^(d*((n*i+m*j)%(m*n)))=x^(d*(n*i+m*j)) := by
    rw [root_exponent x (m*n) (d*((n*i+m*j)%(m*n))) hx,
      Nat.mul_mod_mod,← root_exponent x (m*n) _ hx]
  unfold merge
  rw [h₀,Nat.mul_add,Semiring.pow_add,pow_power,pow_power]
  have e1 : d*(n*i)=n*(d*i) := by grind
  have e2 : d*(m*j)=m*(d*j) := by grind
  rw [e1,e2]

theorem primitive_char_product (x : A) (m n d : Nat)
    (hm : 1<m) (hn : 1<n) (hc : Nat.Coprime m n) (hx : x^(m*n)=1) :
    primitiveChar x (m*n) d = primitiveChar (x^n) m d * primitiveChar (x^m) n d := by
  let L (i : Nat) : A := if Nat.Coprime i m then (x^n)^(d*i) else 0
  let R (j : Nat) : A := if Nat.Coprime j n then (x^m)^(d*j) else 0
  let F (k : Nat) : A := if Nat.Coprime k (m*n) then x^(d*k) else 0
  have hF : primitiveChar x (m*n) d = sumR (List.range (m*n)) F := by
    unfold primitiveChar unitIndices F
    rw [sumR_filtered]
    simp only [decide_eq_true_eq]
  have hL : primitiveChar (x^n) m d = sumR (List.range m) L := by
    unfold primitiveChar unitIndices L
    rw [sumR_filtered]
    simp only [decide_eq_true_eq]
  have hR : primitiveChar (x^m) n d = sumR (List.range n) R := by
    unfold primitiveChar unitIndices R
    rw [sumR_filtered]
    simp only [decide_eq_true_eq]
  have hfac (i j : Nat) : F (merge m n i j)=L i*R j := by
    unfold F L R
    rw [merge_exponent x m n d i j hx]
    have b := merge_unit_iff m n i j hc
    by_cases l : Nat.Coprime i m <;> by_cases r : Nat.Coprime j n
    · have h := b.mpr ⟨l,r⟩
      simp only [ite_eq_left h,ite_eq_left l,ite_eq_left r]
    · have h : ¬ Nat.Coprime (merge m n i j) (m*n) := fun h => r (b.mp h).2
      simp only [ite_eq_right h,ite_eq_left l,ite_eq_right r,Semiring.mul_zero]
    · have h : ¬ Nat.Coprime (merge m n i j) (m*n) := fun h => l (b.mp h).1
      simp only [ite_eq_right h,ite_eq_right l,ite_eq_left r,Semiring.zero_mul]
    · have h : ¬ Nat.Coprime (merge m n i j) (m*n) := fun h => l (b.mp h).1
      simp only [ite_eq_right h,ite_eq_right l,ite_eq_right r,Semiring.zero_mul]
  rw [hF,hL,hR,← sumR_perm (mergedList_perm m n hm hn hc) F]
  unfold mergedList
  rw [sumR_flatMap]
  simp only [hfac,sumR_mul]
  rw [CommSemiring.mul_comm,← sumR_mul]
  apply sumR_congr _
  intro i _
  exact CommSemiring.mul_comm _ _


theorem primitiveChar_mod (x : A) (n d : Nat) (hx : x^n=1) :
    primitiveChar x n d = primitiveChar x n (d%n) := by
  unfold primitiveChar
  apply sumR_congr
  intro u _
  conv => lhs; rw [root_exponent x n (d*u) hx]
  conv => rhs; rw [root_exponent x n ((d%n)*u) hx,Nat.mul_comm (d%n),Nat.mul_mod_mod,Nat.mul_comm u d]

theorem primitive_char_offset_product (x : A) (m n i j : Nat)
    (hm : 1<m) (hn : 1<n) (hc : Nat.Coprime m n) (hx : x^(m*n)=1) (hj : j≤m*n) :
    primitiveChar x (m*n) (i+(m*n-j)) =
      primitiveChar (x^n) m (i%m+(m-j%m)) *
        primitiveChar (x^m) n (i%n+(n-j%n)) := by
  rw [primitive_char_product x m n _ hm hn hc hx]
  have hmx : (x^n)^m=1 := by rw [pow_swap,pow_power]; exact hx
  have hnx : (x^m)^n=1 := by rw [pow_power]; exact hx
  have h1 : primitiveChar (x^n) m (i+(m*n-j)) =
      primitiveChar (x^n) m (i%m+(m-j%m)) := by
    rw [primitiveChar_mod _ m (i+(m*n-j)) hmx,
      mod_offset_reduce (m*n) m i j (by omega) hj (Nat.dvd_mul_right m n)]
    exact (primitiveChar_mod _ m _ hmx).symm
  have h2 : primitiveChar (x^m) n (i+(m*n-j)) =
      primitiveChar (x^m) n (i%n+(n-j%n)) := by
    rw [primitiveChar_mod _ n (i+(m*n-j)) hnx,
      mod_offset_reduce (m*n) n i j (by omega) hj (Nat.dvd_mul_left n m)]
    exact (primitiveChar_mod _ n _ hnx).symm
  rw [h1,h2]


theorem reindexed_primitive_trace (x : A) (m n : Nat)
    (hm : 1<m) (hn : 1<n) (hc : Nat.Coprime m n) (hx : x^(m*n)=1)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Coeff) (hF : Upper f (m*n)) (hf : ZeroAt x f)
    (s t : Nat) (hs : s<m) (ht : t<n) :
    let K := ordinaryMerge m n hm hn hc
    sumR (List.range m) (fun i => sumR (List.range n) (fun j =>
      (f (K i j):A)* (primitiveChar (x^n) m (i+(m-s)) *
                           primitiveChar (x^m) n (j+(n-t)))))=0 := by
  dsimp only
  let K := ordinaryMerge m n hm hn hc
  let test := K s t
  have mN : 1<m*n := by
    have h := Nat.mul_le_mul_left m (show 1≤n by omega)
    rw [Nat.mul_one] at h
    omega
  have ts := ordinaryMerge_spec m n hm hn hc s t
  have h := primitive_trace_relation x (m*n) (m*n) mN hx hInt dom f hF hf test
  rw [Nat.mod_eq_of_lt ts.1,← sumR_perm (ordinaryMerge_perm m n hm hn hc),sumR_flatMap] at h
  rw [← h]
  apply sumR_congr
  intro i hi
  apply sumR_congr
  intro j hj
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  have hh := primitive_char_offset_product x m n (K i j) test hm hn hc hx (Nat.le_of_lt ts.1)
  have spec := ordinaryMerge_spec m n hm hn hc i j
  rw [spec.2.1,spec.2.2,ts.2.1,ts.2.2,Nat.mod_eq_of_lt hi',Nat.mod_eq_of_lt hj',
    Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt ht] at hh
  rw [hh]

end Fourier
end A401089.CRTCharacter
