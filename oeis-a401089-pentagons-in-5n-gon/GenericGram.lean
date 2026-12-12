import GramTensor

namespace A401089.GenericGram
open Lean.Grind PrimitivePolynomial PolynomialFrobenius RootCharacterSum CRTCharacter GramTensor
attribute [local instance] Semiring.natCast Ring.intCast

structure Recovery (m : Nat) where
  keep : Nat → Prop
  matrix : Nat → Nat → Int
  inject : ∀ f : Coeff, (∀ i, i<m → ¬keep i → f i=0) →
    (∀ i, i<m → keep i → Kernel m matrix f i=0) →
    ∀ i, i<m → f i=0

def primeRecovery (p a : Nat) (hp : Prime p) : Recovery (p^(a+1)) where
  keep := fun i => i<p^a*(p-1)
  matrix := primePowerGram (p^a) p
  inject f hcut htest := by
    let s := p^a*(p-1)
    let m := p^(a+1)
    have h := hp.1
    have hs : s≤m := by dsimp [s,m]; rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have hzero (i : Nat) (hi : i<s) : Kernel s (primePowerGram (p^a) p) f i=0 := by
      have h := htest i (Nat.lt_of_lt_of_le hi hs) hi
      unfold Kernel at *
      rw [truncate_sumR _ _ _ hs (by
        intro j hj hJ
        rw [hcut j hJ (by exact Nat.not_lt.mpr hj),Int.mul_zero])] at h
      exact h
    intro i hi
    by_cases h' : i<s
    · exact primePowerGram_injective (p^a) p (Nat.pow_pos (by omega)) (by omega) _ hzero i h'
    · exact hcut i hi h'

def productRecovery (m n : Nat) (hm : 1<m) (hn : 1<n) (hc : Nat.Coprime m n)
    (L : Recovery m) (R : Recovery n) : Recovery (m*n) where
  keep := fun k => L.keep (k%m) ∧ R.keep (k%n)
  matrix := fun i j => L.matrix (i%m) (j%m)*R.matrix (i%n) (j%n)
  inject f hcut htest := by
    let K := ordinaryMerge m n hm hn hc
    let F (i j : Nat) := f (K i j)
    have spec (i j : Nat) (hi : i<m) (hj : j<n) :
        K i j<m*n ∧ K i j%m=i ∧ K i j%n=j := by
      have h := ordinaryMerge_spec m n hm hn hc i j
      simpa only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using h
    have cut (i j : Nat) (hi : i<m) (hj : j<n) (hc : ¬(L.keep i ∧ R.keep j)) :
        F i j=0 := by
      have h := spec i j hi hj
      apply hcut _ h.1
      rw [h.2.1,h.2.2]
      exact hc
    have test (i j : Nat) (hi : i<m) (hj : j<n) (hk : L.keep i) (hk' : R.keep j) :
        TensorKernel m n L.matrix R.matrix F i j=0 := by
      have h := spec i j hi hj
      have hz := htest (K i j) h.1 (by rw [h.2.1,h.2.2]; exact ⟨hk,hk'⟩)
      unfold Kernel at hz
      change sumR (List.range (m*n)) (fun r =>
        (L.matrix (K i j%m) (r%m)*R.matrix (K i j%n) (r%n))*f r)=0 at hz
      rw [h.2.1,h.2.2,← sumR_perm (ordinaryMerge_perm m n hm hn hc),sumR_flatMap] at hz
      rw [explicit_tensor_kernel,← hz]
      apply sumR_congr
      intro u hu
      apply sumR_congr
      intro v hv
      have he := spec u v (List.mem_range.mp hu) (List.mem_range.mp hv)
      rw [he.2.1,he.2.2]
    have eachCol (j : Nat) (hj : j<n) (hk : R.keep j) :
        ∀ i, i<m → Kernel n R.matrix (F i) j=0 := by
      apply L.inject
      · intro i hi hL
        unfold Kernel
        apply sumR_all_zero
        intro r hr
        rw [cut i r hi (List.mem_range.mp hr) (fun h => hL h.1),Int.mul_zero]
      · intro i hi hL
        exact test i j hi hj hL hk
    have each (i : Nat) (hi : i<m) : ∀ j, j<n → F i j=0 := by
      apply R.inject
      · intro j hj hk
        exact cut i j hi hj (fun h => hk h.2)
      · intro j hj hk
        exact eachCol j hj hk i hi
    intro i hi
    have hm0 := Nat.mod_lt i (by omega : 0<m)
    have hn0 := Nat.mod_lt i (by omega : 0<n)
    have e := spec (i%m) (i%n) hm0 hn0
    have h := residue_pair_unique m n _ i hm hn hc e.1 hi e.2.1 e.2.2
    have hz := each (i%m) hm0 (i%n) hn0
    change f (K (i%m) (i%n))=0 at hz
    rwa [h] at hz


theorem extract_prime_power (p n : Nat) (hp : Prime p) (hn : 0<n) :
    ∃ a m : Nat, 0<m ∧ ¬p∣m ∧ n=p^a*m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : p∣n
    · obtain ⟨k,hk⟩ := h
      have p1 := hp.1
      have hk0 : 0<k := by
        by_cases hz : k=0
        · simp [hz] at hk; omega
        · omega
      have hlt : k<n := by
        rw [hk]
        have hh := Nat.mul_lt_mul_of_pos_right p1 hk0
        simpa only [Nat.one_mul] using hh
      obtain ⟨a,m,hm,hnot,he⟩ := ih k hlt hk0
      refine ⟨a+1,m,hm,hnot,?_⟩
      rw [hk,he,Nat.pow_succ]
      grind
    · exact ⟨0,n,hn,h,by simp⟩

inductive FactorTree : Nat → Type where
  | leaf (p a : Nat) (hp : Prime p) : FactorTree (p^(a+1))
  | branch (m n : Nat) (hm : 1<m) (hn : 1<n) (hc : Nat.Coprime m n)
      (left : FactorTree m) (right : FactorTree n) : FactorTree (m*n)

theorem factorTree_exists (n : Nat) (hn : 1<n) : Nonempty (FactorTree n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨p,hp,hd⟩ := has_prime_divisor n hn
    obtain ⟨a,m,hm,hmp,he⟩ := extract_prime_power p n hp (by omega)
    have ha : a≠0 := by
      intro hz
      simp only [hz,Nat.pow_zero,Nat.one_mul] at he
      exact hmp (he ▸ hd)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
    change n=p^(k+1)*m at he
    have hp1 := hp.1
    have hpos : 0<p^k := Nat.pow_pos (by omega)
    have hbig : 1<p^(k+1) := by
      rw [Nat.pow_succ]
      have hh := Nat.mul_le_mul_right p (show 1≤p^k by omega)
      rw [Nat.one_mul] at hh
      omega
    by_cases hm1 : m=1
    · rw [hm1,Nat.mul_one] at he
      exact he.symm ▸ ⟨FactorTree.leaf p k hp⟩
    · have hlt : m<n := by
        rw [he]
        have hh := Nat.mul_lt_mul_of_pos_right hbig hm
        simpa only [Nat.one_mul] using hh
      obtain ⟨t⟩ := ih m hlt (by omega)
      have hc : Nat.Coprime (p^(k+1)) m := ((prime_power_units p k m hp).mpr hmp).symm
      exact he.symm ▸ ⟨FactorTree.branch _ _ hbig (by omega) hc (FactorTree.leaf p k hp) t⟩

def treeRecovery {m : Nat} : FactorTree m → Recovery m
  | .leaf p a hp => primeRecovery p a hp
  | .branch a b ha hb hc l r => productRecovery a b ha hb hc (treeRecovery l) (treeRecovery r)

section Semantic
variable {A : Type} [CommRing A]

def Evaluates (x : A) (m : Nat) (P : Recovery m) : Prop :=
  ∀ i j, i<m → j<m → primitiveChar x m (j+(m-i))=(P.matrix i j:A)

theorem prime_evaluates (x : A) (p a : Nat) (hp : Prime p)
    (hx : IsExactRoot x (p^(a+1)))
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    Evaluates x (p^(a+1)) (primeRecovery p a hp) := by
  intro i j hi hj
  exact prime_power_gram_character x p a i j hp hx dom hi hj

theorem product_evaluates (x : A) (m n : Nat) (hm : 1<m) (hn : 1<n)
    (hc : Nat.Coprime m n) (hx : x^(m*n)=1) (L : Recovery m) (R : Recovery n)
    (hL : Evaluates (x^n) m L) (hR : Evaluates (x^m) n R) :
    Evaluates x (m*n) (productRecovery m n hm hn hc L R) := by
  intro i j hi hj
  rw [primitive_char_offset_product x m n j i hm hn hc hx (Nat.le_of_lt hi),
    hL (i%m) (j%m) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
    hR (i%n) (j%n) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
  change _=((L.matrix (i%m) (j%m)*R.matrix (i%n) (j%n):Int):A)
  rw [Ring.intCast_mul]

theorem retained_independent (x : A) (m : Nat) (hm : 1<m) (hx : x^m=1)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (P : Recovery m) (he : Evaluates x m P) (f : Coeff) (hF : Upper f m)
    (hcut : ∀ i, i<m → ¬ P.keep i → f i=0) (hz : ZeroAt x f) : ∀ i, f i=0 := by
  have hK (i : Nat) (hi : i<m) (_ : P.keep i) : Kernel m P.matrix f i=0 := by
    have h := primitive_trace_relation x m m hm hx hInt dom f hF hz i
    rw [Nat.mod_eq_of_lt hi] at h
    have hj (j : Nat) (hj : j∈List.range m) : (f j:A)*primitiveChar x m (j+(m-i))=
        ((P.matrix i j*f j:Int):A) := by
      rw [he i j hi (List.mem_range.mp hj),Ring.intCast_mul,CommSemiring.mul_comm]
    rw [sumR_congr _ _ _ hj,← sumR_intCast] at h
    have e : ((Kernel m P.matrix f i:Int):A)=0 := h
    apply Classical.byContradiction
    intro hn
    exact hInt _ hn e
  intro i
  by_cases hi : i<m
  · exact P.inject f hcut hK i hi
  · exact hF i (Nat.le_of_not_gt hi)


theorem tree_evaluates (m : Nat) (T : FactorTree m) (x : A)
    (hx : IsExactRoot x m) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    Evaluates x m (treeRecovery T) := by
  induction T generalizing x with
  | leaf p a hp => exact prime_evaluates x p a hp hx dom
  | branch m n hm hn hc l r ihL ihR =>
    have hy : IsExactRoot (x^n) m := root_power_block x n m (by omega) (Nat.mul_comm m n ▸ hx)
    have hz : IsExactRoot (x^m) n := root_power_block x m n (by omega) hx
    exact product_evaluates x m n hm hn hc hx.1 (treeRecovery l) (treeRecovery r)
      (ihL (x^n) hy) (ihR (x^m) hz)

theorem tree_retained_independent (x : A) (m : Nat) (T : FactorTree m) (hm : 1<m)
    (hx : IsExactRoot x m) (hInt : ∀ c : Int, c≠0 → (c:A)≠0)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Coeff) (hF : Upper f m)
    (hcut : ∀ i, i<m → ¬(treeRecovery T).keep i → f i=0) (hz : ZeroAt x f) :
    ∀ i, f i=0 :=
  retained_independent x m hm hx.1 hInt dom (treeRecovery T)
    (tree_evaluates m T x hx dom) f hF hcut hz

end Semantic
end A401089.GenericGram
