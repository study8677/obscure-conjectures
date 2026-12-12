import GenericGram

namespace A401089.TreeReduction
open Lean.Grind PrimitivePolynomial PolynomialFrobenius RootCharacterSum CRTCharacter GramTensor GenericGram

variable {A : Type} [CommRing A]

theorem coprime_power_exact (x : A) (n a : Nat) (hn : 1<n) (ha : 0<a)
    (hc : Nat.Coprime a n) (hx : IsExactRoot x n) : IsExactRoot (x^a) n := by
  constructor
  · rw [pow_swap,hx.1,Semiring.one_pow]
  · intro j hj hjN hzero
    rw [pow_power] at hzero
    have hd := (root_eq_one_iff x n (a*j) (by omega) hx).mp hzero
    obtain ⟨b,k,_,_,hab⟩ := nat_coprime_inverse a n ha hn hc
    have hd' : n∣(a*b)*j := by
      rw [show (a*b)*j=(a*j)*b by grind]
      exact Nat.dvd_mul_right_of_dvd hd b
    rw [hab,Nat.add_mul,Nat.one_mul] at hd'
    have hd2 : n∣(n*k)*j := by
      rw [Nat.mul_assoc]; exact Nat.dvd_mul_right _ _
    have hjd := (Nat.dvd_add_iff_left hd2).mpr hd'
    exact Nat.not_dvd_of_pos_of_lt hj hjN hjd

theorem ordinaryMerge_eval (x : A) (m n i j a b u v : Nat)
    (hm : 1<m) (hn : 1<n) (hc : Nat.Coprime m n) (hx : x^(m*n)=1)
    (hi : i<m) (hj : j<n) (ha : n*a=1+m*u) (hb : m*b=1+n*v) :
    x^(ordinaryMerge m n hm hn hc i j) = ((x^n)^a)^i*((x^m)^b)^j := by
  let p := merge m n ((a*i)%m) ((b*j)%n)
  have hp : p<m*n := Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))
  have hL : p%m=i := by
    unfold p
    rw [merge_mod_left,Nat.mul_mod_mod,← Nat.mul_assoc,ha,Nat.add_mul,Nat.one_mul,
      Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  have hR : p%n=j := by
    unfold p
    rw [merge_mod_right,Nat.mul_mod_mod,← Nat.mul_assoc,hb,Nat.add_mul,Nat.one_mul,
      Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
  have K := ordinaryMerge_spec m n hm hn hc i j
  have he : ordinaryMerge m n hm hn hc i j=p := by
    apply residue_pair_unique m n _ _ hm hn hc K.1 hp
    · rw [hL,K.2.1,Nat.mod_eq_of_lt hi]
    · rw [hR,K.2.2,Nat.mod_eq_of_lt hj]
  rw [he]
  unfold p
  have hh := merge_exponent x m n 1 ((a*i)%m) ((b*j)%n) hx
  simp only [Nat.one_mul] at hh
  rw [hh,pow_power (x^n) a i,pow_power (x^m) b j]
  have hx1 : (x^n)^m=1 := by rw [pow_swap,pow_power]; exact hx
  have hx2 : (x^m)^n=1 := by rw [pow_power]; exact hx
  rw [← root_exponent _ m _ hx1,← root_exponent _ n _ hx2]

attribute [local instance] Semiring.natCast Ring.intCast

noncomputable def treeReduce {m : Nat} : FactorTree m → Coeff → Coeff
  | .leaf p a _ => primePowerReduce (p^a) p
  | .branch m n hm hn hc l r => fun f k =>
    if k<m*n then
      treeReduce l (fun i => treeReduce r (fun j => f (ordinaryMerge m n hm hn hc i j)) (k%n)) (k%m)
    else 0

theorem treeReduce_upper (m : Nat) (T : FactorTree m) (f : Coeff) :
    Upper (treeReduce T f) m := by
  cases T with
  | leaf p a hp =>
    have hh : p^a*(p-1)≤p^(a+1) := by
      rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact fun i hi => primePowerReduce_upper _ _ _ _ (Nat.le_trans hh hi)
  | branch m n hm hn hc l r =>
    intro i hi
    simp only [treeReduce,ite_eq_right (Nat.not_lt.mpr hi)]

theorem treeReduce_zero (m : Nat) (T : FactorTree m) :
    ∀ k, treeReduce T (fun _ => 0) k=0 := by
  induction T with
  | leaf p a hp =>
    intro k
    simp [treeReduce,primePowerReduce]
  | branch m n hm hn hc l r ihL ihR =>
    intro k
    simp only [treeReduce]
    split
    · have hh : (fun _ : Nat => treeReduce r (fun _ => 0) (k%n))=(fun _ => 0) :=
        funext (fun _ => ihR _)
      rw [hh,ihL]
    · rfl

theorem ordinaryMerge_bounded_spec (m n i j : Nat) (hm : 1<m) (hn : 1<n)
    (hc : Nat.Coprime m n) (hi : i<m) (hj : j<n) :
    ordinaryMerge m n hm hn hc i j<m*n ∧
    ordinaryMerge m n hm hn hc i j % m=i ∧ ordinaryMerge m n hm hn hc i j % n=j := by
  simpa only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using ordinaryMerge_spec m n hm hn hc i j

theorem treeReduce_kept (m : Nat) (T : FactorTree m) (f : Coeff) (k : Nat) (hk : k<m)
    (h : ¬(treeRecovery T).keep k) : treeReduce T f k=0 := by
  induction T generalizing f k with
  | leaf p a hp =>
    change ¬ k<p^a*(p-1) at h
    rw [treeReduce,primePowerReduce,ite_eq_right h]
  | branch m n hm hn hc l r ihL ihR =>
    change ¬((treeRecovery l).keep (k%m) ∧ (treeRecovery r).keep (k%n)) at h
    simp only [treeReduce,ite_eq_left hk]
    by_cases hl : (treeRecovery l).keep (k%m)
    · have hr : ¬(treeRecovery r).keep (k%n) := fun hh => h ⟨hl,hh⟩
      have hz : (fun i => treeReduce r (fun j => f (ordinaryMerge m n hm hn hc i j)) (k%n)) =
          (fun _ => 0) := funext (fun i => ihR _ _ (Nat.mod_lt _ (by omega)) hr)
      rw [hz,treeReduce_zero]
    · exact ihL _ _ (Nat.mod_lt _ (by omega)) hl

theorem horner_product (x : A) (m n a b u v : Nat)
    (hm : 1<m) (hn : 1<n) (hc : Nat.Coprime m n) (hx : x^(m*n)=1)
    (ha : n*a=1+m*u) (hb : m*b=1+n*v) (f : Coeff) :
    horner x f (m*n) =
      sumR (List.range m) (fun i => sumR (List.range n) (fun j =>
        (f (ordinaryMerge m n hm hn hc i j):A)*(((x^n)^a)^i*((x^m)^b)^j))) := by
  rw [horner_sumR,← sumR_perm (ordinaryMerge_perm m n hm hn hc),sumR_flatMap]
  apply sumR_congr
  intro i hi
  apply sumR_congr
  intro j hj
  rw [ordinaryMerge_eval x m n i j a b u v hm hn hc hx (List.mem_range.mp hi) (List.mem_range.mp hj) ha hb]

theorem sumR_factor_product (li lj : List Nat) (X Y : Nat → A) (f : Nat → Nat → Int) :
    sumR li (fun i => sumR lj (fun j => (f i j:A)*(X i*Y j))) =
      sumR li (fun i => X i * sumR lj (fun j => (f i j:A)*Y j)) := by
  apply sumR_congr
  intro i _
  rw [← sumR_mul]
  apply sumR_congr
  intro j _
  grind

theorem treeReduce_preserves_horner (m : Nat) (T : FactorTree m) (x : A)
    (hx : IsExactRoot x m) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Coeff) : horner x f m = horner x (treeReduce T f) m := by
  induction T generalizing x f with
  | leaf p a hp => exact reduction_preserves_horner x p a hp hx dom f
  | branch m n hm hn hc l r ihL ihR =>
    obtain ⟨a,u,ha0,haL,ha⟩ := nat_coprime_inverse n m (by omega) hm hc.symm
    obtain ⟨b,v,hb0,hbL,hb⟩ := nat_coprime_inverse m n (by omega) hn hc
    let y := (x^n)^a
    let z := (x^m)^b
    have hy : IsExactRoot y m := coprime_power_exact _ _ _ hm ha0 haL
      (root_power_block x n m (by omega) (Nat.mul_comm m n ▸ hx))
    have hz : IsExactRoot z n := coprime_power_exact _ _ _ hn hb0 hbL
      (root_power_block x m n (by omega) hx)
    let K := ordinaryMerge m n hm hn hc
    let F (i j : Nat) := f (K i j)
    let G (i j : Nat) := treeReduce r (F i) j
    let H (i j : Nat) := treeReduce l (fun t => G t j) i
    let M (B : Nat → Nat → Int) :=
      sumR (List.range m) (fun i => sumR (List.range n) (fun j => (B i j:A)*(y^i*z^j)))
    have orig : horner x f (m*n) = M F := horner_product x m n a b u v hm hn hc hx.1 ha hb f
    have red : horner x (treeReduce (.branch m n hm hn hc l r) f) (m*n) = M H := by
      rw [horner_product x m n a b u v hm hn hc hx.1 ha hb]
      unfold M
      apply sumR_congr
      intro i hi
      apply sumR_congr
      intro j hj
      have hs := ordinaryMerge_bounded_spec m n i j hm hn hc (List.mem_range.mp hi) (List.mem_range.mp hj)
      change ((treeReduce (.branch m n hm hn hc l r) f (K i j):Int):A)*(y^i*z^j) =
        (H i j:A)*(y^i*z^j)
      congr 2
      change _ = treeReduce l (fun t => treeReduce r (fun s => f (K t s)) j) i
      simp only [treeReduce,ite_eq_left hs.1,K,hs.2.1,hs.2.2]
    rw [orig,red]
    have one : M F = M G := by
      unfold M
      rw [sumR_factor_product,sumR_factor_product]
      apply sumR_congr
      intro i _
      congr 1
      rw [← horner_sumR,← horner_sumR]
      exact ihR z hz (F i)
    have two : M G = M H := by
      unfold M
      rw [sumR_swap_lists (List.range m) (List.range n) (fun i j => (G i j:A)*(y^i*z^j)),
        sumR_swap_lists (List.range m) (List.range n) (fun i j => (H i j:A)*(y^i*z^j))]
      simp only [CommSemiring.mul_comm (a := y^_) (b := z^_)]
      rw [sumR_factor_product _ _ (fun j => z^j) (fun i => y^i) (fun j i => G i j),
        sumR_factor_product _ _ (fun j => z^j) (fun i => y^i) (fun j i => H i j)]
      apply sumR_congr
      intro j _
      congr 1
      rw [← horner_sumR,← horner_sumR]
      exact ihL y hy (fun i => G i j)
    exact one.trans two

theorem tree_zero_iff_reduced (x : A) (m : Nat) (T : FactorTree m) (hm : 1<m)
    (hx : IsExactRoot x m) (hInt : ∀ c : Int, c≠0 → (c:A)≠0)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) (f : Coeff) (hF : Upper f m) :
    ZeroAt x f ↔ ∀ i, treeReduce T f i=0 := by
  have he := treeReduce_preserves_horner m T x hx dom f
  have hu := treeReduce_upper m T f
  constructor
  · intro h
    have hh := zeroAt_bound x f m hF h
    rw [he] at hh
    exact tree_retained_independent x m T hm hx hInt dom _ hu
      (fun i hi hk => treeReduce_kept m T f i hi hk) ⟨m,hu,hh⟩
  · intro h
    refine ⟨m,hF,?_⟩
    rw [he,show treeReduce T f=(fun _ => 0) from funext h,horner_zero]

theorem treeReduce_congr (m : Nat) (T : FactorTree m) (f g : Coeff)
    (h : ∀ k, k<m → f k=g k) : treeReduce T f=treeReduce T g := by
  induction T generalizing f g with
  | leaf p a hp =>
    let l := p^a
    have hM : p^(a+1)=l*p := Nat.pow_succ p a
    have hL : 0<l := Nat.pow_pos (by have := hp.1; omega)
    funext k
    simp only [treeReduce,primePowerReduce]
    split
    next hk =>
      have hBound : l*(p-1)≤l*p := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have hh : l*p=l*(p-1)+l := by
        have := hp.1
        rw [show p=p-1+1 by omega,Nat.mul_add,Nat.mul_one]
        have he : p-1+1-1=p-1 := by omega
        rw [he]
      rw [h k (by rw [hM]; exact Nat.lt_of_lt_of_le hk hBound)]
      rw [h (k%l+l*(p-1)) (by rw [hM,hh]; have := Nat.mod_lt k hL; omega)]
    next => rfl
  | branch m n hm hn hc l r ihL ihR =>
    funext k
    simp only [treeReduce]
    split
    · have he (i : Nat) : treeReduce r (fun j => f (ordinaryMerge m n hm hn hc i j)) =
          treeReduce r (fun j => g (ordinaryMerge m n hm hn hc i j)) := by
        apply ihR
        intro j _
        exact h _ (ordinaryMerge_spec m n hm hn hc i j).1
      rw [ihL _ _ (fun i _ => congrFun (he i) (k%n))]
    · rfl

theorem prime_power_gt_one (p a : Nat) (hp : Prime p) : 1<p^(a+1) := by
  have hp1 := hp.1
  rw [Nat.pow_succ]
  have hh := Nat.mul_le_mul_right p (Nat.pow_pos (n := a) (by omega : 0<p))
  exact Nat.lt_of_lt_of_le hp1 (by simpa using hh)

noncomputable def crtRow (m n : Nat) (hm : 1<m) (hn : 1<n)
    (hc : Nat.Coprime m n) (f : Coeff) (i j : Nat) : Int :=
  if j<n then f (ordinaryMerge m n hm hn hc i j) else 0

theorem crtRow_upper (m n : Nat) (hm : 1<m) (hn : 1<n)
    (hc : Nat.Coprime m n) (f : Coeff) (i : Nat) : Upper (crtRow m n hm hn hc f i) n := by
  intro j hj
  simp [crtRow,Nat.not_lt.mpr hj]

theorem sparse_prime_axis_splits (x z : A) (p a n : Nat) (hp : Prime p)
    (T : FactorTree n) (hn : 1<n) (hc : Nat.Coprime (p^(a+1)) n)
    (hx : IsExactRoot x (p^(a+1)*n)) (hz : IsExactRoot z n)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Coeff) (hF : Upper f (p^(a+1)*n)) (hzero : ZeroAt x f)
    (hempty : ∀ r, r<p^a → ∃ e, e<p ∧ ∀ k, k<p^(a+1)*n →
      k%(p^(a+1))=r+p^a*e → f k=0) :
    ∀ i, i<p^(a+1) →
      ZeroAt z (fun j =>
        if j<n then f (ordinaryMerge (p^(a+1)) n
          (prime_power_gt_one p a hp)
          hn hc i j) else 0) := by
  have hp1 := hp.1
  let l := p^a
  let m := p^(a+1)
  have hL : 0<l := Nat.pow_pos (by omega)
  have hM : m=l*p := Nat.pow_succ p a
  have hm : 1<m := prime_power_gt_one p a hp
  have hprod : 1<m*n := by have hh := Nat.mul_le_mul_left m (show 1≤n by omega); simp at hh; omega
  let K := ordinaryMerge m n hm hn hc
  let F (i j : Nat) : Int := if j<n then f (K i j) else 0
  let G (i j : Nat) : Int := treeReduce T (F i) j
  have Gdef (i j : Nat) : G i j = treeReduce T (fun t => f (K i t)) j := by
    apply congrFun (treeReduce_congr _ _ _ _ _)
    intro t ht
    simp [F,ht]
  let tree : FactorTree (m*n) := .branch m n hm hn hc (.leaf p a hp) T
  have Z := (tree_zero_iff_reduced x (m*n) tree hprod hx hInt dom f hF).mp hzero
  have main (i j : Nat) (hi : i<l*(p-1)) (hj : j<n) :
      G i j=G (i%l+l*(p-1)) j := by
    have hib : i<m := by
      rw [hM]
      exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hs := ordinaryMerge_bounded_spec m n i j hm hn hc hib hj
    have hh := Z (K i j)
    change treeReduce tree f (K i j)=0 at hh
    simp only [tree,treeReduce] at hh
    have hkij : K i j < m*n := hs.1
    rw [ite_eq_left hkij] at hh
    change primePowerReduce l p
      (fun t => treeReduce T (fun w => f (K t w)) (K i j%n)) (K i j%m)=0 at hh
    have hki : K i j%m=i := hs.2.1
    have hkj : K i j%n=j := hs.2.2
    rw [hki,hkj,primePowerReduce,ite_eq_left hi] at hh
    rw [Gdef,Gdef]
    omega
  have ibound (r d : Nat) (hr : r<l) (hd : d<p) : r+l*d<m := by
    have h1 := Nat.mul_le_mul_left l (show d+1≤p by omega)
    rw [Nat.mul_add,Nat.mul_one] at h1
    omega
  have line (r d j : Nat) (hr : r<l) (hd : d<p) (hj : j<n) :
      G (r+l*d) j=G (r+l*(p-1)) j := by
    by_cases h : d=p-1
    · rw [h]
    have h1 := Nat.mul_le_mul_left l (show d+1≤p-1 by omega)
    rw [Nat.mul_add,Nat.mul_one] at h1
    have hh := main (r+l*d) j (by omega) hj
    rwa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr] at hh
  intro i hi
  change ZeroAt z (F i)
  apply (tree_zero_iff_reduced z n T hn hz hInt dom (F i) (by
    intro j hj; simp [F,Nat.not_lt.mpr hj])).mpr
  intro j
  by_cases hj : j<n
  · let r := i%l
    let d := i/l
    have hr : r<l := Nat.mod_lt _ hL
    have hd : d<p := (Nat.div_lt_iff_lt_mul hL).mpr (Nat.mul_comm p l ▸ (hM ▸ hi))
    obtain ⟨e,he,hE⟩ := hempty r hr
    have hUb := ibound r e hr he
    have heF : F (r+l*e)=(fun _ => 0) := by
      funext t
      unfold F
      split
      next ht =>
        have hs := ordinaryMerge_bounded_spec m n (r+l*e) t hm hn hc hUb ht
        exact hE _ hs.1 hs.2.1
      next => rfl
    have heG : G (r+l*e) j=0 := by
      change treeReduce T (F (r+l*e)) j=0
      rw [heF,treeReduce_zero]
    have hlast := (line r e j hr he hj).symm.trans heG
    have hi' : r+l*d=i := Nat.mod_add_div i l
    exact (hi' ▸ line r d j hr hd hj).trans hlast
  · exact treeReduce_upper n T (F i) j (Nat.le_of_not_gt hj)
theorem zero_if_all_crt_rows (x z : A) (m n : Nat) (L : FactorTree m) (R : FactorTree n)
    (hm : 1<m) (hn : 1<n) (hc : Nat.Coprime m n)
    (hx : IsExactRoot x (m*n)) (hz : IsExactRoot z n)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Coeff) (hF : Upper f (m*n)) (hrows : ∀ i, i<m → ZeroAt z (crtRow m n hm hn hc f i)) :
    ZeroAt x f := by
  have hprod : 1<m*n := by have hh := Nat.mul_le_mul_left m (show 1≤n by omega); simp at hh; omega
  apply (tree_zero_iff_reduced x (m*n) (.branch m n hm hn hc L R) hprod hx hInt dom f hF).mpr
  intro k
  simp only [treeReduce]
  split
  · let K := ordinaryMerge m n hm hn hc
    have hR (i : Nat) (hi : i<m) : treeReduce R (fun j => f (K i j)) (k%n)=0 := by
      have he : treeReduce R (fun j => f (K i j)) =
          treeReduce R (crtRow m n hm hn hc f i) := by
        apply treeReduce_congr
        intro j hj
        simp [crtRow,K,hj]
      rw [he]
      exact (tree_zero_iff_reduced z n R hn hz hInt dom _ (crtRow_upper m n hm hn hc f i)).mp
        (hrows i hi) _
    change treeReduce L (fun i => treeReduce R (fun j => f (K i j)) (k%n)) (k%m)=0
    rw [treeReduce_congr m L _ (fun _ => 0) hR,treeReduce_zero]
  · rfl

def residuePiece (m n : Nat) (f : Coeff) (i k : Nat) : Int :=
  if k<m*n ∧ k%m=i then f k else 0

theorem residuePiece_upper (m n : Nat) (f : Coeff) (i : Nat) :
    Upper (residuePiece m n f i) (m*n) := by
  intro k hk
  simp [residuePiece,Nat.not_lt.mpr hk]

theorem crtRow_residuePiece (m n : Nat) (hm : 1<m) (hn : 1<n)
    (hc : Nat.Coprime m n) (f : Coeff) (i t : Nat) (ht : t<m) :
    crtRow m n hm hn hc (residuePiece m n f i) t =
      if t=i then crtRow m n hm hn hc f t else fun _ => 0 := by
  funext j
  by_cases hj : j<n
  · have hs := ordinaryMerge_bounded_spec m n t j hm hn hc ht hj
    simp only [crtRow,ite_eq_left hj,residuePiece,hs.1,hs.2.1,true_and]
    by_cases he : t=i <;> simp [crtRow,hj,he]
  · by_cases he : t=i <;> simp [crtRow,hj,he]

theorem sparse_prime_residue_pieces (x z : A) (p a n : Nat) (hp : Prime p)
    (T : FactorTree n) (hn : 1<n) (hc : Nat.Coprime (p^(a+1)) n)
    (hx : IsExactRoot x (p^(a+1)*n)) (hz : IsExactRoot z n)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Coeff) (hF : Upper f (p^(a+1)*n)) (hzero : ZeroAt x f)
    (hempty : ∀ r, r<p^a → ∃ e, e<p ∧ ∀ k, k<p^(a+1)*n →
      k%(p^(a+1))=r+p^a*e → f k=0) :
    ∀ i, ZeroAt x (residuePiece (p^(a+1)) n f i) := by
  let m := p^(a+1)
  have hm : 1<m := prime_power_gt_one p a hp
  have hr := sparse_prime_axis_splits x z p a n hp T hn hc hx hz hInt dom f hF hzero hempty
  intro i
  apply zero_if_all_crt_rows x z m n (.leaf p a hp) T hm hn hc hx hz hInt dom _
    (residuePiece_upper m n f i)
  intro t ht
  rw [crtRow_residuePiece m n hm hn hc f i t ht]
  split
  · exact hr t ht
  · exact ⟨0,fun _ _ => rfl,rfl⟩
theorem missing_cutoff_digit (p : Nat) (digits : List Nat) (h : digits.length<p) :
    ∃ e, e<p ∧ e∉digits := by
  classical
  apply Classical.byContradiction
  intro hc
  have hs : List.range p ⊆ digits := fun i hi => Classical.byContradiction (fun hni => hc ⟨i,List.mem_range.mp hi,hni⟩)
  have hh := List.nodup_range.length_le_of_subset hs
  rw [List.length_range] at hh
  omega

theorem sparse_short_prime_residue_pieces (x z : A) (p a n : Nat) (hp : Prime p)
    (T : FactorTree n) (hn : 1<n) (hc : Nat.Coprime (p^(a+1)) n)
    (hx : IsExactRoot x (p^(a+1)*n)) (hz : IsExactRoot z n)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Coeff) (hF : Upper f (p^(a+1)*n)) (hzero : ZeroAt x f)
    (digits : List Nat) (hshort : digits.length<p)
    (hsupp : ∀ k, f k≠0 → (k%(p^(a+1)))/p^a∈digits) :
    ∀ i, ZeroAt x (residuePiece (p^(a+1)) n f i) := by
  obtain ⟨e,hep,he⟩ := missing_cutoff_digit p digits hshort
  apply sparse_prime_residue_pieces x z p a n hp T hn hc hx hz hInt dom f hF hzero
  intro r hr
  refine ⟨e,hep,?_⟩
  intro k _ hk
  apply Classical.byContradiction
  intro h
  have hd := hsupp k h
  rw [hk, Nat.add_mul_div_left _ _ (Nat.pow_pos (by have := hp.1; omega)),
    Nat.div_eq_of_lt hr,Nat.zero_add] at hd
  exact he hd

theorem prime_axis_reduced_lines (x : A) (p a n : Nat) (hp : Prime p)
    (T : FactorTree n) (hn : 1<n) (hc : Nat.Coprime (p^(a+1)) n)
    (hx : IsExactRoot x (p^(a+1)*n))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Coeff) (hF : Upper f (p^(a+1)*n)) :
    let m := p^(a+1)
    let l := p^a
    let hm := prime_power_gt_one p a hp
    let F (i : Nat) := treeReduce T (crtRow m n hm hn hc f i)
    ZeroAt x f ↔ ∀ i, i<l*(p-1) → F i=F (i%l+l*(p-1)) := by
  dsimp only
  let m := p^(a+1)
  let l := p^a
  have hm := prime_power_gt_one p a hp
  let K := ordinaryMerge m n hm hn hc
  let F (i : Nat) := treeReduce T (crtRow m n hm hn hc f i)
  have Fdef (i : Nat) : F i=treeReduce T (fun j => f (K i j)) := by
    apply treeReduce_congr
    intro j hj
    simp [crtRow,K,hj]
  let tree : FactorTree (m*n) := .branch m n hm hn hc (.leaf p a hp) T
  have hprod : 1<m*n := by have hh := Nat.mul_le_mul_left m (show 1≤n by omega); simp at hh; omega
  have red (k : Nat) (hk : k<m*n) :
      treeReduce tree f k =
        primePowerReduce l p (fun i => treeReduce T (fun j => f (K i j)) (k%n)) (k%m) := by
    simp [tree,treeReduce,hk,K,l]
  rw [tree_zero_iff_reduced x (m*n) tree hprod hx hInt dom f hF]
  change (∀ k, treeReduce tree f k=0) ↔ ∀ i, i<l*(p-1) → F i=F (i%l+l*(p-1))
  constructor
  · intro h i hi
    have him : i<m := by
      exact Nat.lt_of_lt_of_le hi (by rw [show m=l*p by exact Nat.pow_succ p a]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    funext j
    by_cases hj : j<n
    · have hs := ordinaryMerge_bounded_spec m n i j hm hn hc him hj
      have hk : K i j<m*n := hs.1
      have hki : K i j%m=i := hs.2.1
      have hkj : K i j%n=j := hs.2.2
      have hh := h (K i j)
      rw [red _ hk,hki,hkj,primePowerReduce,ite_eq_left hi] at hh
      rw [Fdef,Fdef]
      omega
    · exact (treeReduce_upper _ T _ _ (Nat.le_of_not_gt hj)).trans
        (treeReduce_upper _ T _ _ (Nat.le_of_not_gt hj)).symm
  · intro h k
    by_cases hk : k<m*n
    · rw [red _ hk,primePowerReduce]
      split
      next hi =>
        have hh := congrFun (h _ hi) (k%n)
        rw [Fdef,Fdef] at hh
        exact Int.sub_eq_zero.mpr hh
      next => rfl
    · exact treeReduce_upper _ tree _ _ (Nat.le_of_not_gt hk)


def mask (N m : Nat) (f : Coeff) (t k : Nat) : Int :=
  if k<N ∧ k%m=t then f k else 0

theorem mask_upper (N m : Nat) (f : Coeff) (t : Nat) : Upper (mask N m f t) N := by
  intro k hk
  simp [mask,Nat.not_lt.mpr hk]

/-- A split remains valid after arbitrary deletion of input terms. -/
def HereditarySplit (x : A) (N : Nat) (f : Coeff) (m : Nat) : Prop :=
  ∀ g : Coeff, Upper g N → (∀ k, g k≠0 → f k≠0) →
    ZeroAt x g → ∀ t, ZeroAt x (mask N m g t)

theorem sparse_prime_hereditary (x z : A) (p a n : Nat) (hp : Prime p)
    (T : FactorTree n) (hn : 1<n) (hc : Nat.Coprime (p^(a+1)) n)
    (hx : IsExactRoot x (p^(a+1)*n)) (hz : IsExactRoot z n)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Coeff) (digits : List Nat) (hshort : digits.length<p)
    (hsupp : ∀ k, f k≠0 → (k%(p^(a+1)))/p^a∈digits) :
    HereditarySplit x (p^(a+1)*n) f (p^(a+1)) := by
  intro g hG hsub hg t
  exact sparse_short_prime_residue_pieces x z p a n hp T hn hc hx hz hInt dom
    g hG hg digits hshort (fun k hk => hsupp k (hsub k hk)) t

inductive SplitPlan (x : A) (N : Nat) (f : Coeff) : Nat → Prop
  | unit : SplitPlan x N f 1
  | extend (a b : Nat) (ha : 1<a) (hb : 0<b) (hc : Nat.Coprime a b)
      (h : HereditarySplit x N f a) (t : SplitPlan x N f b) :
      SplitPlan x N f (a*b)

theorem combined_mask (N a b : Nat) (f : Coeff) (ha : 1<a) (hb : 0<b)
    (hc : Nat.Coprime a b) (i : Nat) (hi : i<a*b) :
    mask N (a*b) f i = mask N b (mask N a f (i%a)) (i%b) := by
  by_cases hB : 1<b
  · have hab : 0<a*b := Nat.mul_pos (by omega) hb
    have he (k : Nat) : k%(a*b)=i ↔ k%a=i%a ∧ k%b=i%b := by
      have h1 := Nat.mod_mod_of_dvd k (Nat.dvd_mul_right a b)
      have h2 := Nat.mod_mod_of_dvd k (Nat.dvd_mul_left b a)
      constructor
      · intro h
        rw [h] at h1 h2
        exact ⟨h1.symm,h2.symm⟩
      · intro h
        exact residue_pair_unique a b _ _ ha hB hc (Nat.mod_lt _ hab) hi
          (h1.trans h.1) (h2.trans h.2)
    funext k
    by_cases hk : k<N
    · simp only [mask,hk,true_and,he]
      by_cases ha' : k%a=i%a <;> by_cases hb' : k%b=i%b <;> simp [ha',hb']
    · simp [mask,hk]
  · have hb' : b=1 := by omega
    subst b
    funext k
    simp only [Nat.mul_one] at hi ⊢
    by_cases hk : k<N <;> simp [mask,Nat.mod_one,Nat.mod_eq_of_lt hi,hk]

theorem plan_hereditary (x : A) (N : Nat) (f : Coeff) (m : Nat) (plan : SplitPlan x N f m) :
    HereditarySplit x N f m := by
  induction plan with
  | unit =>
    intro g hg _ hz t
    cases t with
    | zero =>
      have he : mask N 1 g 0=g := by
        funext k
        by_cases hk : k<N
        · simp [mask,hk,Nat.mod_one]
        · simp [mask,hk,hg _ (Nat.le_of_not_gt hk)]
      rwa [he]
    | succ t =>
      have he : mask N 1 g (t+1)=(fun _ => 0) := by
        funext k
        simp [mask,Nat.mod_one]
      rw [he]
      exact ⟨0,fun _ _ => rfl,rfl⟩
  | extend a b ha hb hc hx hplan ih =>
    intro g hg hsub hz t
    by_cases ht : t<a*b
    · rw [combined_mask N a b g ha hb hc t ht]
      apply ih (mask N a g (t%a)) (mask_upper N a g (t%a))
      · intro k hk
        apply hsub k
        intro hh
        exact hk (by simp [mask,hh])
      · exact hx g hg hsub hz (t%a)
    · have he : mask N (a*b) g t=(fun _ => 0) := by
        funext k
        have hn : k%(a*b)≠t := by
          have h := Nat.mod_lt k (Nat.mul_pos (show 0<a from by omega) hb)
          omega
        simp [mask,hn]
      rw [he]
      exact ⟨0,fun _ _ => rfl,rfl⟩


theorem crtRow_mask_low_digit (p a n : Nat) (hp : Prime p) (hn : 1<n)
    (hc : Nat.Coprime (p^(a+1)) n) (f : Coeff) (i t : Nat) (hi : i<p^(a+1)) :
    let m := p^(a+1)
    let hm := prime_power_gt_one p a hp
    crtRow m n hm hn hc (mask (m*n) (p^a) f t) i =
      if i%p^a=t then crtRow m n hm hn hc f i else fun _ => 0 := by
  dsimp only
  let m := p^(a+1)
  let l := p^a
  let hm := prime_power_gt_one p a hp
  let K := ordinaryMerge m n hm hn hc
  have hLM : l∣m := ⟨p,Nat.pow_succ p a⟩
  funext j
  by_cases hj : j<n
  · have hs := ordinaryMerge_bounded_spec m n i j hm hn hc hi hj
    have he : K i j%l=i%l := (Nat.mod_mod_of_dvd _ hLM).symm.trans (congrArg (·%l) hs.2.1)
    change crtRow m n hm hn hc (mask (m*n) l f t) i j =
      (if i%l=t then crtRow m n hm hn hc f i else fun _ => 0) j
    have hK : K i j<m*n := hs.1
    by_cases ht : i%l=t <;> simp [crtRow,mask,hj,← show K=ordinaryMerge m n hm hn hc from rfl,hK,he,ht]
  · by_cases ht : i%l=t <;> simp [crtRow,hj,ht,l]

theorem low_digits_hereditary (x : A) (p a n : Nat) (hp : Prime p)
    (T : FactorTree n) (hn : 1<n) (hc : Nat.Coprime (p^(a+1)) n)
    (hx : IsExactRoot x (p^(a+1)*n))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Coeff) : HereditarySplit x (p^(a+1)*n) f (p^a) := by
  intro g hg _ hz t
  let m := p^(a+1)
  let l := p^a
  let hm := prime_power_gt_one p a hp
  have hM : m=l*p := Nat.pow_succ p a
  have hL : 0<l := Nat.pow_pos (by have := hp.1; omega)
  let F := mask (m*n) l g t
  have hrows := (prime_axis_reduced_lines x p a n hp T hn hc hx hInt dom g hg).mp hz
  apply (prime_axis_reduced_lines x p a n hp T hn hc hx hInt dom F (mask_upper (m*n) l g t)).mpr
  intro i hi
  let j := i%l+l*(p-1)
  have hBound : l*(p-1)≤m := by
    rw [hM]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have him : i<m := Nat.lt_of_lt_of_le hi hBound
  have hjm : j<m := by
    have h := Nat.mod_lt i hL
    have hh : m=l*(p-1)+l := by
      rw [hM,← Nat.mul_succ]
      exact congrArg (l*·) (by have := hp.1; omega)
    omega
  have he : j%l=i%l := by simp [j]
  have hiF := crtRow_mask_low_digit p a n hp hn hc g i t him
  have hjF := crtRow_mask_low_digit p a n hp hn hc g j t hjm
  change treeReduce T (crtRow m n hm hn hc F i)=treeReduce T (crtRow m n hm hn hc F j)
  change crtRow m n hm hn hc F i=(if i%l=t then crtRow m n hm hn hc g i else fun _ => 0) at hiF
  change crtRow m n hm hn hc F j=(if j%l=t then crtRow m n hm hn hc g j else fun _ => 0) at hjF
  rw [hiF,hjF,he]
  split
  · exact hrows i hi
  · rfl


def cutoffModulus (bound : Nat) {m : Nat} : FactorTree m → Nat
  | .leaf p a _ => if bound<p then p^(a+1) else p^a
  | .branch _ _ _ _ _ l r => cutoffModulus bound l * cutoffModulus bound r

theorem cutoffModulus_pos (bound m : Nat) (T : FactorTree m) : 0<cutoffModulus bound T := by
  induction T with
  | leaf p a hp =>
    simp only [cutoffModulus]
    have h := hp.1
    split <;> exact Nat.pow_pos (by omega)
  | branch m n hm hn hc l r ihL ihR =>
    exact Nat.mul_pos ihL ihR

theorem cutoffModulus_dvd (bound m : Nat) (T : FactorTree m) : cutoffModulus bound T∣m := by
  induction T with
  | leaf p a hp =>
    simp only [cutoffModulus]
    split
    · exact Nat.dvd_refl _
    · exact ⟨p,Nat.pow_succ _ _⟩
  | branch m n hm hn hc l r ihL ihR =>
    exact Nat.mul_dvd_mul ihL ihR

theorem hereditary_split_combined (x : A) (N : Nat) (f : Coeff) (a b : Nat)
    (ha : 0<a) (hb : 0<b) (hc : Nat.Coprime a b)
    (hL : HereditarySplit x N f a) (hR : HereditarySplit x N f b) :
    HereditarySplit x N f (a*b) := by
  by_cases ha1 : 1<a
  · have h (g : Coeff) (hg : Upper g N) (hs : ∀ k, g k≠0 → f k≠0)
        (hz : ZeroAt x g) (t : Nat) : ZeroAt x (mask N (a*b) g t) := by
      by_cases ht : t<a*b
      · rw [combined_mask N a b g ha1 hb hc t ht]
        apply hR (mask N a g (t%a)) (mask_upper N a g (t%a))
        · intro k hk
          apply hs k
          intro hK
          exact hk (by simp [mask,hK])
        · exact hL g hg hs hz (t%a)
      · have he : mask N (a*b) g t=(fun _ => 0) := by
          funext k
          have hn : k%(a*b)≠t := by have h := Nat.mod_lt k (Nat.mul_pos ha hb); omega
          simp [mask,hn]
        rw [he]
        exact ⟨0,fun _ _ => rfl,rfl⟩
    exact h
  · have h : a=1 := by omega
    simpa [h] using hR

theorem tree_cutoff_with_complement (x : A) (f : Coeff) (terms : List Nat) (bound : Nat)
    (hle : terms.length≤bound) (hcover : ∀ k, f k≠0 → k∈terms)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (m : Nat) (T : FactorTree m) (n : Nat) (hn : 1<n) (hc : Nat.Coprime m n)
    (hx : IsExactRoot x (m*n)) : HereditarySplit x (m*n) f (cutoffModulus bound T) := by
  induction T generalizing n with
  | leaf p a hp =>
    obtain ⟨R⟩ := factorTree_exists n hn
    simp only [cutoffModulus]
    split
    next hbig =>
      have hz : IsExactRoot (x^(p^(a+1))) n := root_power_block x (p^(a+1)) n
        (Nat.pow_pos (by have := hp.1; omega)) hx
      let digs := terms.map (fun k => (k%(p^(a+1)))/p^a)
      exact sparse_prime_hereditary x _ p a n hp R hn hc hx hz hInt dom f digs
        (by rw [List.length_map]; omega) (fun k hk => List.mem_map.mpr ⟨k,hcover k hk,rfl⟩)
    next _ => exact low_digits_hereditary x p a n hp R hn hc hx hInt dom f
  | branch a b ha hb hab l r ihL ihR =>
    have hnL : 1<b*n := by have h := Nat.mul_le_mul_left b (show 1≤n by omega); simp at h; omega
    have hnR : 1<a*n := by have h := Nat.mul_le_mul_left a (show 1≤n by omega); simp at h; omega
    have hca : a.Coprime n := Nat.Coprime.coprime_mul_right hc
    have hcb : b.Coprime n := Nat.Coprime.coprime_mul_left hc
    have eL : a*(b*n)=a*b*n := (Nat.mul_assoc a b n).symm
    have eR : b*(a*n)=a*b*n := by rw [← Nat.mul_assoc,Nat.mul_comm b a]
    have hL := eL ▸ ihL (b*n) hnL (hab.mul_right hca) (eL.symm ▸ hx)
    have hR := eR ▸ ihR (a*n) hnR (hab.symm.mul_right hcb) (eR.symm ▸ hx)
    have hS : (cutoffModulus bound l).Coprime (cutoffModulus bound r) :=
      Nat.Coprime.coprime_dvd_right (cutoffModulus_dvd bound b r)
        (Nat.Coprime.coprime_dvd_left (cutoffModulus_dvd bound a l) hab)
    exact hereditary_split_combined x _ f _ _ (cutoffModulus_pos bound a l)
      (cutoffModulus_pos bound b r) hS hL hR

theorem tree_cutoff_of_branch (x : A) (f : Coeff) (terms : List Nat) (bound : Nat)
    (hle : terms.length≤bound) (hcover : ∀ k, f k≠0 → k∈terms)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (m n : Nat) (L : FactorTree m) (R : FactorTree n) (hm : 1<m) (hn : 1<n)
    (hc : Nat.Coprime m n) (hx : IsExactRoot x (m*n)) :
    HereditarySplit x (m*n) f (cutoffModulus bound L * cutoffModulus bound R) := by
  have e : n*m=m*n := Nat.mul_comm _ _
  have hL := tree_cutoff_with_complement x f terms bound hle hcover hInt dom m L n hn hc hx
  have hR := e ▸ tree_cutoff_with_complement x f terms bound hle hcover hInt dom n R m hm hc.symm (e.symm ▸ hx)
  have hS : (cutoffModulus bound L).Coprime (cutoffModulus bound R) :=
    Nat.Coprime.coprime_dvd_right (cutoffModulus_dvd bound n R)
      (Nat.Coprime.coprime_dvd_left (cutoffModulus_dvd bound m L) hc)
  exact hereditary_split_combined x _ f _ _ (cutoffModulus_pos bound m L)
    (cutoffModulus_pos bound n R) hS hL hR


theorem prime_le_ten (p : Nat) (hp : Prime p) (h : p≤10) :
    p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
  have h1 := hp.1
  have h4 : p≠4 := by intro e; subst p; have h := hp.2 2 (by decide); omega
  have h6 : p≠6 := by intro e; subst p; have h := hp.2 2 (by decide); omega
  have h8 : p≠8 := by intro e; subst p; have h := hp.2 2 (by decide); omega
  have h9 : p≠9 := by intro e; subst p; have h := hp.2 3 (by decide); omega
  have h10 : p≠10 := by intro e; subst p; have h := hp.2 2 (by decide); omega
  omega

theorem prime_divisor_210 (p : Nat) (hp : Prime p) (h : p∣210) :
    p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
  have hp1 := hp.1
  have h' : p∣2*(3*(5*7)) := h
  rcases prime_dvd_mul hp h' with h2 | h'
  · exact Or.inl (by have := Nat.le_of_dvd (by decide : 0<2) h2; omega)
  rcases prime_dvd_mul hp h' with h3 | h'
  · have hbound := Nat.le_of_dvd (by decide : 0<3) h3
    have q : p≠2 := by intro e; subst p; exact (by decide : ¬2∣3) h3
    exact Or.inr (Or.inl (by omega))
  rcases prime_dvd_mul hp h' with h5 | h7
  · have h5' := Nat.le_of_dvd (by decide : 0<5) h5
    obtain hp2 | hp3 | hEq | hp7 := prime_le_ten p hp (by omega)
    · subst p; exact False.elim ((by decide : ¬2∣5) h5)
    · subst p; exact False.elim ((by decide : ¬3∣5) h5)
    · exact Or.inr (Or.inr (Or.inl hEq))
    · omega
  · have h7' := Nat.le_of_dvd (by decide : 0<7) h7
    obtain hp2 | hp3 | hp5 | hEq := prime_le_ten p hp (by omega)
    · subst p; exact False.elim ((by decide : ¬2∣7) h7)
    · subst p; exact False.elim ((by decide : ¬3∣7) h7)
    · subst p; exact False.elim ((by decide : ¬5∣7) h7)
    · exact Or.inr (Or.inr (Or.inr hEq))

theorem gcd_210_prime_power (p a : Nat) (hp : Prime p) (hle : p≤10) :
    Nat.gcd (p^(a+1)) 210=p := by
  have h (c : Nat) (hc : c*p=210) (hpC : Nat.Coprime p c) :
      Nat.gcd (p^(a+1)) 210=p := by
    rw [← hc,Nat.pow_succ,Nat.gcd_mul_right,(hpC.pow_left a).gcd_eq_one,Nat.one_mul]
  rcases prime_le_ten p hp hle with e | e | e | e
  · subst p; exact h 105 (by decide) (by decide)
  · subst p; exact h 70 (by decide) (by decide)
  · subst p; exact h 42 (by decide) (by decide)
  · subst p; exact h 30 (by decide) (by decide)

theorem cutoff_ten_gcd (m : Nat) (T : FactorTree m) :
    cutoffModulus 10 T * Nat.gcd m 210=m := by
  induction T with
  | leaf p a hp =>
    simp only [cutoffModulus]
    split
    next hbig =>
      have hD : ¬p∣210 := fun h => by
        rcases prime_divisor_210 p hp h with e | e | e | e <;> omega
      rw [((prime_power_units p a 210 hp).mpr hD).symm.gcd_eq_one,Nat.mul_one]
    next hle =>
      rw [gcd_210_prime_power p a hp (by omega),Nat.pow_succ]
  | branch m n hm hn hc l r ihL ihR =>
    simp only [cutoffModulus,hc.mul_gcd]
    rw [show cutoffModulus 10 l*cutoffModulus 10 r*(m.gcd 210*n.gcd 210)=
      (cutoffModulus 10 l*m.gcd 210)*(cutoffModulus 10 r*n.gcd 210) by grind,ihL,ihR]

theorem prime_two : Prime 2 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have h := Nat.le_of_dvd (by decide : 0<2) hd
  have h0 := Nat.pos_of_dvd_of_pos hd (by decide : 0<2)
  omega

theorem prime_five : Prime 5 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have h := Nat.le_of_dvd (by decide : 0<5) hd
  have h0 := Nat.pos_of_dvd_of_pos hd (by decide : 0<5)
  have h2 : d≠2 := by intro e; subst d; exact (by decide : ¬2∣5) hd
  have h3 : d≠3 := by intro e; subst d; exact (by decide : ¬3∣5) hd
  have h4 : d≠4 := by intro e; subst d; exact (by decide : ¬4∣5) hd
  omega

theorem ten_terms_pentagon_modulus (x : A) (n : Nat) (hn : 0<n)
    (hx : IsExactRoot x (10*n))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Coeff) (terms : List Nat) (hterms : terms.length≤10)
    (hsupp : ∀ k, f k≠0 → k∈terms) :
    HereditarySplit x (10*n) f (n / Nat.gcd n 21) := by
  have h : ∀ M, (2∣M) → (5∣M) → ∀ T : FactorTree M, IsExactRoot x M →
      HereditarySplit x M f (cutoffModulus 10 T) := by
    intro M h2 h5 T hX
    cases T with
    | leaf p a hp =>
      have h2' := prime_dvd_pow prime_two (a+1) h2
      have h5' := prime_dvd_pow prime_five (a+1) h5
      have e2 : 2=p := (hp.2 _ h2').resolve_left (by decide)
      have e5 : 5=p := (hp.2 _ h5').resolve_left (by decide)
      omega
    | branch m n hm hn hc L R =>
      exact tree_cutoff_of_branch x f terms 10 hterms hsupp hInt dom m n L R hm hn hc hX
  obtain ⟨T⟩ := factorTree_exists (10*n) (by omega)
  have he := cutoff_ten_gcd (10*n) T
  have hg : Nat.gcd (10*n) 210=10*Nat.gcd n 21 := Nat.gcd_mul_left 10 n 21
  have hp : 0<Nat.gcd (10*n) 210 := Nat.gcd_pos_of_pos_left _ (by omega)
  have heq : cutoffModulus 10 T = n / Nat.gcd n 21 := by
    calc
      cutoffModulus 10 T = (10*n)/Nat.gcd (10*n) 210 := by
        rw [← Nat.mul_div_cancel (cutoffModulus 10 T) hp,he]
      _ = n / Nat.gcd n 21 := by rw [hg,Nat.mul_div_mul_left _ _ (by decide : 0<10)]
  rw [← heq]
  exact h (10*n) (Nat.dvd_trans (by decide : 2∣10) (Nat.dvd_mul_right _ _))
    (Nat.dvd_trans (by decide : 5∣10) (Nat.dvd_mul_right _ _)) T hx


theorem sumR_one_key (li : List Nat) (hL : li.Nodup) (key : Nat) (hk : key∈li) (a : A) :
    sumR li (fun j => if j=key then a else 0)=a := by
  induction li with
  | nil => cases hk
  | cons h li ih =>
    obtain ⟨hne, hnd⟩ := List.nodup_cons.mp hL
    change (if h=key then a else 0)+sumR li (fun j => if j=key then a else 0)=a
    by_cases he : h=key
    · subst h
      rw [ite_eq_left rfl,sumR_all_zero _ _ (fun j hj => ite_eq_right (by
        intro h; subst j; exact hne hj)),Semiring.add_zero]
    · have hm : key∈li := (List.mem_cons.mp hk).resolve_left (Ne.symm he)
      rw [ite_eq_right he,ih hnd hm]; grind

def normalizedClass (m n : Nat) (f : Coeff) (t j : Nat) : Int :=
  if j<n then f (t+m*j) else 0

theorem horner_normalizedClass (x : A) (m n : Nat) (hm : 0<m) (f : Coeff) (t : Nat) (ht : t<m) :
    horner x (mask (m*n) m f t) (m*n) =
      x^t * horner (x^m) (normalizedClass m n f t) n := by
  rw [horner_sumR,← sumR_perm (digitGrid_perm m n hm)]
  unfold digitGrid
  rw [sumR_flatMap,horner_sumR]
  let Q := x^t * sumR (List.range n) (fun j => (normalizedClass m n f t j:A)*(x^m)^j)
  change _=Q
  suffices H : sumR (List.range m) (fun i => if i=t then Q else 0)=Q by
    rw [← H]
    apply sumR_congr
    intro i hi
    have hiM := List.mem_range.mp hi
    have red (j : Nat) (hj : j∈List.range n) : (i+m*j) % m = i ∧ i+m*j<m*n := by
      refine ⟨by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hiM],?_⟩
      have h := Nat.mul_le_mul_left m (show j+1≤n from List.mem_range.mp hj)
      rw [Nat.mul_add,Nat.mul_one] at h
      omega
    by_cases he : i=t
    · subst i
      rw [ite_eq_left rfl]
      unfold Q
      rw [← sumR_mul]
      apply sumR_congr
      intro j hj
      have hh := red j hj
      rw [mask,ite_eq_left ⟨hh.2,hh.1⟩,normalizedClass,ite_eq_left (List.mem_range.mp hj),
        Semiring.pow_add,pow_power]
      grind
    · rw [ite_eq_right he]
      apply sumR_all_zero
      intro j hj
      have hh := red j hj
      rw [mask,ite_eq_right (fun h => he (hh.1.symm.trans h.2)),Ring.intCast_zero,Semiring.zero_mul]
  exact sumR_one_key _ List.nodup_range t (List.mem_range.mpr ht) Q

theorem zero_iff_normalizedClass (x : A) (m n : Nat) (hm : 0<m) (hn : 0<n) (f : Coeff) (t : Nat) (ht : t<m)
    (hUnit : x^(m*n)=1) (hone : (1:A)≠0)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    ZeroAt x (mask (m*n) m f t) ↔ ZeroAt (x^m) (normalizedClass m n f t) := by
  have hF : Upper (normalizedClass m n f t) n := by
    intro j hj
    simp [normalizedClass,Nat.not_lt.mpr hj]
  have hM := mask_upper (m*n) m f t
  have hH := horner_normalizedClass x m n hm f t ht
  have hT : x^t≠0 := by
    intro hT
    have hN := Nat.mul_le_mul_left m (show 1≤n by omega)
    rw [Nat.mul_one] at hN
    have he : m*n=t+(m*n-t) := by omega
    rw [he,Semiring.pow_add,hT,Semiring.zero_mul] at hUnit
    exact hone hUnit.symm
  constructor
  · intro hz
    have he := zeroAt_bound x _ _ hM hz
    rw [hH] at he
    exact ⟨n,hF,(dom _ _ he).resolve_left hT⟩
  · intro hz
    have he := zeroAt_bound (x^m) _ _ hF hz
    refine ⟨m*n,hM,?_⟩
    rw [hH,he,Semiring.mul_zero]


def coefficientsOf : List Nat → Coeff
  | [] => fun _ => 0
  | k::ks => add (monomial k) (coefficientsOf ks)

theorem coefficientsOf_supported (terms : List Nat) (k : Nat) :
    coefficientsOf terms k≠0 → k∈terms := by
  induction terms with
  | nil => simp [coefficientsOf]
  | cons t terms ih =>
    intro h
    by_cases he : k=t
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons.mpr (Or.inr (ih (by
        intro hz; exact h (by simp [coefficientsOf,add,monomial,he,hz]))))

theorem coefficientsOf_upper (terms : List Nat) (N : Nat) (h : ∀ k∈terms, k<N) :
    Upper (coefficientsOf terms) N := by
  intro k hk
  apply Classical.byContradiction
  intro hne
  exact (Nat.not_lt.mpr hk) (h k (coefficientsOf_supported terms k hne))

theorem horner_coefficientsOf (x : A) (terms : List Nat) (N : Nat) (h : ∀ k∈terms, k<N) :
    horner x (coefficientsOf terms) N = sumR terms (fun k => x^k) := by
  induction terms with
  | nil => simp [coefficientsOf,horner_zero,sumR]
  | cons k ks ih =>
    have hk := h k (List.mem_cons_self)
    have hks (j : Nat) (hj : j∈ks) : j<N := h _ (List.mem_cons_of_mem _ hj)
    simp only [coefficientsOf,horner_add,
      horner_pad x (monomial k) (k+1) N (upper_monomial k) hk,horner_monomial,ih hks]
    rfl

theorem ten_powers_split_normalized (x : A) (n : Nat) (hn : 0<n)
    (hx : IsExactRoot x (10*n))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (terms : List Nat) (hterms : terms.length≤10)
    (hB : ∀ k∈terms, k<10*n) (hzero : sumR terms (fun k => x^k)=0) :
    let d := Nat.gcd n 21
    let q := n/d
    IsExactRoot (x^q) (10*d) ∧
    ∀ t, t<q → ZeroAt (x^q) (normalizedClass q (10*d) (coefficientsOf terms) t) := by
  let d := Nat.gcd n 21
  let q := n/d
  have hd : 0<d := Nat.gcd_pos_of_pos_left 21 hn
  have hq : 0<q := (Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n 21)) hd)
  have hmul : q*(10*d)=10*n := by
    have he : q*d=n := Nat.div_mul_cancel (Nat.gcd_dvd_left n 21)
    rw [show q*(10*d)=10*(q*d) by grind,he]
  have hUnit : IsExactRoot x (q*(10*d)) := hmul.symm ▸ hx
  have hF := coefficientsOf_upper terms (10*n) hB
  have hz : ZeroAt x (coefficientsOf terms) := ⟨10*n,hF,by
    rw [horner_coefficientsOf x terms (10*n) hB,hzero]⟩
  have hp := ten_terms_pentagon_modulus x n hn hx hInt dom _ terms hterms
    (coefficientsOf_supported terms) _ hF (fun _ h => h) hz
  refine ⟨root_power_block x q (10*d) hq hUnit,?_⟩
  intro t ht
  have hh : ZeroAt x (mask (q*(10*d)) q (coefficientsOf terms) t) := by rw [hmul]; exact hp t
  have hOne : (1:A)≠0 := by simpa [Ring.intCast_one] using hInt 1 (by decide)
  exact (zero_iff_normalizedClass x q (10*d) hq (by omega) _ _ ht hUnit.1 hOne dom).mp hh


def normalizedTerms (m t : Nat) : List Nat → List Nat
  | [] => []
  | k::ks => if k%m=t then k/m :: normalizedTerms m t ks else normalizedTerms m t ks

theorem normalizedTerms_length (m t : Nat) (terms : List Nat) :
    (normalizedTerms m t terms).length≤terms.length := by
  induction terms with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    simp only [normalizedTerms]
    split <;> simp <;> omega

theorem normalizedTerms_bounded (m n t : Nat) (hm : 0<m) (terms : List Nat)
    (h : ∀ k∈terms, k<m*n) : ∀ j∈normalizedTerms m t terms, j<n := by
  induction terms with
  | nil => simp [normalizedTerms]
  | cons k ks ih =>
    intro j hj
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [normalizedTerms] at hj
    split at hj
    · rcases List.mem_cons.mp hj with eq | hmem
      · subst j
        exact (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [Nat.mul_comm] using h k List.mem_cons_self)
      · exact ht j hmem
    · exact ht j hj

theorem normalizedClass_coefficientsOf (m n t : Nat) (hm : 0<m) (ht : t<m)
    (terms : List Nat) (h : ∀ k∈terms, k<m*n) :
    normalizedClass m n (coefficientsOf terms) t = coefficientsOf (normalizedTerms m t terms) := by
  funext j
  by_cases hj : j<n
  · simp only [normalizedClass,ite_eq_left hj]
    clear hj
    induction terms with
    | nil => rfl
    | cons k ks ih =>
      have hks := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      simp only [coefficientsOf,add,hks,normalizedTerms,monomial]
      have eq : t+m*j=k ↔ k%m=t ∧ j=k/m := by
        constructor
        · intro e
          rw [← e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht,
            Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt ht,Nat.zero_add]
          exact ⟨rfl,rfl⟩
        · rintro ⟨e,rfl⟩
          rw [← e]
          exact Nat.mod_add_div _ _
      by_cases hk : k%m=t
      · simp [hk,eq,coefficientsOf,add,monomial]
      · simp [hk,eq]
  · have hU := coefficientsOf_upper (normalizedTerms m t terms) n (normalizedTerms_bounded m n t hm terms h)
    simp [normalizedClass,hj,hU j (Nat.le_of_not_gt hj)]

theorem ten_powers_split_normalized_sums (x : A) (n : Nat) (hn : 0<n)
    (hx : IsExactRoot x (10*n))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (terms : List Nat) (hterms : terms.length≤10)
    (hB : ∀ k∈terms, k<10*n) (hzero : sumR terms (fun k => x^k)=0) :
    let d := Nat.gcd n 21
    let q := n/d
    IsExactRoot (x^q) (10*d) ∧
    ∀ t, t<q → sumR (normalizedTerms q t terms) (fun j => (x^q)^j)=0 := by
  obtain ⟨hRoot,hZero⟩ := ten_powers_split_normalized x n hn hx hInt dom terms hterms hB hzero
  refine ⟨hRoot,?_⟩
  intro t ht
  let d := Nat.gcd n 21
  let q := n/d
  have hd : 0<d := Nat.gcd_pos_of_pos_left 21 hn
  have hq : 0<q := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n 21)) hd
  have hN : q*(10*d)=10*n := by
    have he : q*d=n := Nat.div_mul_cancel (Nat.gcd_dvd_left n 21)
    rw [show q*(10*d)=10*(q*d) by grind,he]
  have hB' (k : Nat) (hk : k∈terms) : k<q*(10*d) := by rw [hN]; exact hB k hk
  have hJ := normalizedTerms_bounded q (10*d) t hq terms hB'
  have hz := hZero t ht
  rw [normalizedClass_coefficientsOf q (10*d) t hq ht terms hB'] at hz
  have he := zeroAt_bound (x^q) _ (10*d) (coefficientsOf_upper _ _ hJ) hz
  rwa [horner_coefficientsOf (x^q) _ _ hJ] at he


theorem prime_axis_reduced_lines_at_modulus (x : A) (p a m n : Nat) (hp : Prime p)
    (hm : 1<m) (hPow : m=p^(a+1)) (T : FactorTree n) (hn : 1<n) (hc : Nat.Coprime m n)
    (hx : IsExactRoot x (m*n))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Coeff) (hF : Upper f (m*n)) :
    let l := p^a
    let F (i : Nat) := treeReduce T (crtRow m n hm hn hc f i)
    ZeroAt x f ↔ ∀ i, i<l*(p-1) → F i=F (i%l+l*(p-1)) := by
  subst m
  exact prime_axis_reduced_lines x p a n hp T hn hc hx hInt dom f hF

theorem prime_axis_row_values_equal (x z : A) (p n : Nat) (hp : Prime p)
    (T : FactorTree n) (hn : 1<n) (hc : Nat.Coprime p n)
    (hx : IsExactRoot x (p*n)) (hz : IsExactRoot z n)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Coeff) (hF : Upper f (p*n)) (hzero : ZeroAt x f) :
    ∀ i, i<p → horner z (crtRow p n hp.1 hn hc f i) n =
      horner z (crtRow p n hp.1 hn hc f (p-1)) n := by
  have rows := (prime_axis_reduced_lines_at_modulus x p 0 p n hp hp.1
    (Nat.pow_one p).symm T hn hc hx hInt dom f hF).mp hzero
  have hh : ∀ i, i<p-1 → treeReduce T (crtRow p n hp.1 hn hc f i) =
      treeReduce T (crtRow p n hp.1 hn hc f (p-1)) := by
    simpa [Nat.pow_zero,Nat.mod_one] using rows
  intro i hi
  by_cases hi' : i<p-1
  · rw [treeReduce_preserves_horner n T z hz dom (crtRow p n hp.1 hn hc f i),
        treeReduce_preserves_horner n T z hz dom (crtRow p n hp.1 hn hc f (p-1)),hh i hi']
  · have h : i=p-1 := by omega
    rw [h]

def crtBucketExponents (m n i : Nat) : List Nat → List Nat
  | [] => []
  | k::ks => if k%m=i then k%n :: crtBucketExponents m n i ks else crtBucketExponents m n i ks

theorem crtBucketExponents_bounded (m n i : Nat) (hn : 0<n) (terms : List Nat) :
    ∀ j∈crtBucketExponents m n i terms, j<n := by
  induction terms with
  | nil => simp [crtBucketExponents]
  | cons k ks ih =>
    intro j hj
    simp only [crtBucketExponents] at hj
    split at hj
    · rcases List.mem_cons.mp hj with rfl | h
      · exact Nat.mod_lt _ hn
      · exact ih _ h
    · exact ih _ hj

theorem crtRow_coefficientsOf (m n : Nat) (hm : 1<m) (hn : 1<n)
    (hc : Nat.Coprime m n) (i : Nat) (hi : i<m) (terms : List Nat)
    (h : ∀ k∈terms, k<m*n) :
    crtRow m n hm hn hc (coefficientsOf terms) i = coefficientsOf (crtBucketExponents m n i terms) := by
  funext j
  by_cases hj : j<n
  · let k := ordinaryMerge m n hm hn hc i j
    have hK := ordinaryMerge_bounded_spec m n i j hm hn hc hi hj
    simp only [crtRow,ite_eq_left hj]
    change coefficientsOf terms k=_
    induction terms with
    | nil => rfl
    | cons v vs ih =>
      have hv := h v List.mem_cons_self
      have htail := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
      simp only [coefficientsOf,add,htail,crtBucketExponents,monomial]
      have he : k=v ↔ v%m=i ∧ j=v%n := by
        constructor
        · rintro rfl
          exact ⟨hK.2.1,hK.2.2.symm⟩
        · intro hV
          exact residue_pair_unique m n k v hm hn hc hK.1 hv
            (hK.2.1.trans hV.1.symm) (hK.2.2.trans hV.2)
      by_cases hV : v%m=i <;> simp [hV,he,coefficientsOf,add,monomial]
  · have hU := coefficientsOf_upper _ n (crtBucketExponents_bounded m n i (by omega) terms)
    simp [crtRow,hj,hU j (Nat.le_of_not_gt hj)]

theorem prime_axis_bucket_sums_equal (x z : A) (p n : Nat) (hp : Prime p)
    (T : FactorTree n) (hn : 1<n) (hc : Nat.Coprime p n)
    (hx : IsExactRoot x (p*n)) (hz : IsExactRoot z n)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (terms : List Nat) (hB : ∀ k∈terms, k<p*n) (hzero : sumR terms (fun k => x^k)=0) :
    ∀ i, i<p → sumR (crtBucketExponents p n i terms) (fun k => z^k) =
      sumR (crtBucketExponents p n (p-1) terms) (fun k => z^k) := by
  have hU := coefficientsOf_upper terms (p*n) hB
  have hZ : ZeroAt x (coefficientsOf terms) :=
    ⟨p*n,hU,by rw [horner_coefficientsOf _ _ _ hB,hzero]⟩
  intro i hi
  have h := prime_axis_row_values_equal x z p n hp T hn hc hx hz hInt dom _ hU hZ i hi
  have hp1 := hp.1
  rw [crtRow_coefficientsOf p n hp1 hn hc i hi terms hB,
      crtRow_coefficientsOf p n hp1 hn hc (p-1) (by omega) terms hB,
      horner_coefficientsOf _ _ _ (crtBucketExponents_bounded p n i (by omega) terms),
      horner_coefficientsOf _ _ _ (crtBucketExponents_bounded p n (p-1) (by omega) terms)] at h
  exact h


def sevenLeft (j : Fin 3) : Fin 7 := ⟨j.val+1,by have := j.isLt; omega⟩
def sevenRight (j : Fin 3) : Fin 7 := ⟨6-j.val,by omega⟩

theorem seven_two_singleton_pairs (f a b c : Nat)
    (hf : 2≤f) (ha : 1≤a) (hb : 1≤b) (hc : 1≤c)
    (h : f+2*(a+b+c)≤10) :
    (a=1 ∧ b=1) ∨ (a=1 ∧ c=1) ∨ (b=1 ∧ c=1) := by omega

theorem list_length_one_singleton {α : Type} (l : List α) (h : l.length=1) :
    ∃ v, l=[v] := by
  cases l with
  | nil => simp at h
  | cons v l =>
    cases l with
    | nil => exact ⟨v,rfl⟩
    | cons w l => simp at h

theorem seven_common_bucket_zero (B : Fin 7 → List A) (s : A)
    (hSum : ∀ j, (B j).foldr (·+·) 0=s)
    (hFix : (B 0).length%2=0)
    (hMir : ∀ j, (B (sevenLeft j)).length=(B (sevenRight j)).length)
    (hTotal : (B 0).length+2*((B (sevenLeft 0)).length+(B (sevenLeft 1)).length+
      (B (sevenLeft 2)).length)≤10)
    (hDistinct : ∀ j k : Fin 3, j≠k → ∀ a b c d : A,
      B (sevenLeft j)=[a] → B (sevenRight j)=[b] →
      B (sevenLeft k)=[c] → B (sevenRight k)=[d] → a*b≠c*d) : s=0 := by
  apply Classical.byContradiction
  intro hs
  have hOcc (j : Fin 7) : 0<(B j).length := by
    have h := hSum j
    cases hB : B j with
    | nil => rw [hB] at h; exact False.elim (hs h.symm)
    | cons v l => simp
  have h0 := hOcc 0
  have havePair (j k : Fin 3) (h : j≠k)
      (hj : (B (sevenLeft j)).length=1) (hk : (B (sevenLeft k)).length=1) : False := by
    obtain ⟨a,ha⟩ := list_length_one_singleton (B (sevenLeft j)) hj
    obtain ⟨b,hb⟩ := list_length_one_singleton (B (sevenRight j)) ((hMir j).symm.trans hj)
    obtain ⟨c,hc⟩ := list_length_one_singleton (B (sevenLeft k)) hk
    obtain ⟨d,hd⟩ := list_length_one_singleton (B (sevenRight k)) ((hMir k).symm.trans hk)
    have hsa := hSum (sevenLeft j)
    have hsb := hSum (sevenRight j)
    have hsc := hSum (sevenLeft k)
    have hsd := hSum (sevenRight k)
    rw [ha] at hsa; rw [hb] at hsb; rw [hc] at hsc; rw [hd] at hsd
    exact hDistinct j k h a b c d ha hb hc hd (by
      simp only [List.foldr_cons,List.foldr_nil,Semiring.add_zero] at hsa hsb hsc hsd
      rw [hsa,hsb,hsc,hsd])
  rcases seven_two_singleton_pairs _ _ _ _ (by omega)
    (hOcc (sevenLeft 0)) (hOcc (sevenLeft 1)) (hOcc (sevenLeft 2)) hTotal with
    hpair | hpair | hpair
  · exact havePair 0 1 (by decide) hpair.1 hpair.2
  · exact havePair 0 2 (by decide) hpair.1 hpair.2
  · exact havePair 1 2 (by decide) hpair.1 hpair.2


theorem root_left_cancel (x a b : A) (n e : Nat) (hn : 0<n) (hx : x^n=1)
    (h : x^e*a=x^e*b) : a=b := by
  have hE : e%n+(n-e%n)=n := by have h := Nat.mod_lt e hn; omega
  have hX : x^e*x^(n-e%n)=1 := by
    rw [root_exponent x n e hx,← Semiring.pow_add,hE,hx]
  have he := congrArg (fun q => x^(n-e%n)*q) h
  calc
    a = (x^e*x^(n-e%n))*a := by rw [hX,Semiring.one_mul]
    _ = x^(n-e%n)*(x^e*a) := by grind
    _ = x^(n-e%n)*(x^e*b) := he
    _ = (x^e*x^(n-e%n))*b := by grind
    _ = b := by rw [hX,Semiring.one_mul]

theorem exact_root_power_injective (x : A) (n i j : Nat) (hn : 0<n)
    (hx : IsExactRoot x n) (hi : i<n) (hj : j<n)
    (h : x^i=x^j) : i=j := by
  have no (a b : Nat) (ha : a<b) (hb : b<n) (hP : x^a=x^b) : False := by
    have e : b=a+(b-a) := by omega
    have hC : x^a*(1:A)=x^a*x^(b-a) := by
      rw [Semiring.mul_one,← Semiring.pow_add,← e]
      exact hP
    have hh : (1:A)=x^(b-a) := root_left_cancel x _ _ n a hn hx.1 hC
    exact hx.2 (b-a) (by omega) (by omega) hh.symm
  by_cases hlt : i<j
  · exact False.elim (no i j hlt hj h)
  · by_cases hgt : j<i
    · exact False.elim (no j i hgt hi h.symm)
    · omega

theorem distinct_products_of_index (z : A) (m step offset k l a b c d : Nat)
    (hm : 0<m) (hz : z^m=1) (h5 : IsExactRoot (z^step) 5)
    (hk : k<5) (hl : l<5) (hne : k≠l)
    (hab : (a+b)%m=(offset+step*k)%m) (hcd : (c+d)%m=(offset+step*l)%m) :
    z^a*z^b≠z^c*z^d := by
  intro h
  rw [← Semiring.pow_add,← Semiring.pow_add] at h
  have he (a b : Nat) (heq : a%m=b%m) : z^a=z^b := by
    rw [root_exponent z m a hz,root_exponent z m b hz,heq]
  rw [he _ _ hab,he _ _ hcd,Semiring.pow_add,Semiring.pow_add,← pow_power z step k,← pow_power z step l] at h
  exact hne (exact_root_power_injective _ 5 _ _ (by decide) h5 hk hl
    (root_left_cancel z _ _ m offset hm hz h))


def sevenValues {α : Type} (L : Nat → Nat) (V : Nat → α) (j : Nat) :
    List (Nat×Nat) → List α
  | [] => []
  | (a,b)::ps =>
    (if L a=j then [V a] else []) ++ (if L b=j then [V b] else []) ++ sevenValues L V j ps

theorem sevenValues_len_push {α : Type} (L : Nat → Nat) (V : Nat → α) (j a b : Nat)
    (ps : List (Nat×Nat)) :
    (sevenValues L V j ((a,b)::ps)).length =
      (if L a=j then 1 else 0)+(if L b=j then 1 else 0)+(sevenValues L V j ps).length := by
  simp only [sevenValues,List.length_append]
  by_cases ha : L a=j <;> by_cases hb : L b=j <;> simp [ha,hb]

theorem seven_pair_mirrored (a b : Nat) (ha : a<7) (hb : b<7) (h : (a+b)%7=0)
    (k : Nat) (hk : 0<k) (hk7 : k<7) : (a=k ↔ b=7-k) ∧ (b=k ↔ a=7-k) := by
  omega

theorem sevenValues_fixed_and_mirrored {α : Type} (L : Nat → Nat) (V : Nat → α)
    (ps : List (Nat×Nat)) (hL : ∀ t, t∈ps → L t.1<7 ∧ L t.2<7 ∧ (L t.1+L t.2)%7=0) :
    (sevenValues L V 0 ps).length%2=0 ∧
      ∀ j, 0<j → j<7 →
        (sevenValues L V j ps).length=(sevenValues L V (7-j) ps).length := by
  induction ps with
  | nil => simp [sevenValues]
  | cons t ts ih =>
    obtain ⟨a,b⟩ := t
    obtain ⟨ha,hb,hAB⟩ := hL (a,b) List.mem_cons_self
    dsimp only at ha hb hAB
    obtain ⟨ho,hm⟩ := ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))
    constructor
    · have h0 : L a=0 ↔ L b=0 := by omega
      rw [sevenValues_len_push]
      by_cases hA : L a=0
      · rw [ite_eq_left hA,ite_eq_left (h0.mp hA)]
        omega
      · rw [ite_eq_right hA,ite_eq_right (fun hh => hA (h0.mpr hh))]
        omega
    · intro j hj hj7
      obtain ⟨e1,e2⟩ := seven_pair_mirrored (L a) (L b) ha hb hAB j hj hj7
      rw [sevenValues_len_push,sevenValues_len_push,hm _ hj hj7]
      simp only [← e1,← e2]
      omega

theorem seven_partition_mass (a : Nat) (h : a<7) :
    (if a=0 then 1 else 0)+(if a=1 then 1 else 0)+(if a=2 then 1 else 0)+
    (if a=3 then 1 else 0)+(if a=4 then 1 else 0)+(if a=5 then 1 else 0)+
    (if a=6 then 1 else 0)=1 := by
  have hh : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def sevenMass {α : Type} (B : Nat → List α) : Nat :=
  (B 0).length+(B 1).length+(B 2).length+(B 3).length+(B 4).length+(B 5).length+(B 6).length

theorem sevenValues_mass {α : Type} (L : Nat → Nat) (V : Nat → α)
    (ps : List (Nat×Nat)) (hL : ∀ t, t∈ps → L t.1<7 ∧ L t.2<7) :
    sevenMass (fun j => sevenValues L V j ps)=2*ps.length := by
  induction ps with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨a,b⟩ := t
    have hAB := hL (a,b) List.mem_cons_self
    have hT := ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))
    have aM := seven_partition_mass (L a) hAB.1
    have bM := seven_partition_mass (L b) hAB.2
    unfold sevenMass at hT ⊢
    dsimp only at hT
    simp only [sevenValues_len_push,List.length_cons]
    omega

theorem sevenValues_mem {α : Type} (L : Nat → Nat) (V : Nat → α) (j : Nat) (ps : List (Nat×Nat)) (v : α) :
    v∈sevenValues L V j ps ↔ ∃ t∈ps, (L t.1=j ∧ V t.1=v) ∨ (L t.2=j ∧ V t.2=v) := by
  induction ps with
  | nil => simp [sevenValues]
  | cons t ts ih =>
    obtain ⟨a,b⟩ := t
    rw [sevenValues,List.mem_append,List.mem_append,ih]
    constructor
    · intro hh
      rcases hh with (hx | hx) | hx
      · by_cases he : L a=j
        · rw [ite_eq_left he,List.mem_singleton] at hx
          exact ⟨(a,b),List.mem_cons_self,Or.inl ⟨he,hx.symm⟩⟩
        · rw [ite_eq_right he] at hx
          exact False.elim (List.not_mem_nil hx)
      · by_cases he : L b=j
        · rw [ite_eq_left he,List.mem_singleton] at hx
          exact ⟨(a,b),List.mem_cons_self,Or.inr ⟨he,hx.symm⟩⟩
        · rw [ite_eq_right he] at hx
          exact False.elim (List.not_mem_nil hx)
      · obtain ⟨t,ht,ht'⟩ := hx
        exact ⟨t,List.mem_cons_of_mem _ ht,ht'⟩
    · rintro ⟨t,ht,hh⟩
      rcases List.mem_cons.mp ht with rfl | htail
      · rcases hh with ⟨he,hv⟩ | ⟨he,hv⟩
        · exact Or.inl (Or.inl (by rw [ite_eq_left he,List.mem_singleton]; exact hv.symm))
        · exact Or.inl (Or.inr (by rw [ite_eq_left he,List.mem_singleton]; exact hv.symm))
      · exact Or.inr ⟨t,htail,hh⟩

theorem sevenValues_products_unique (L : Nat → Nat) (V : Nat → A)
    (ps : List (Nat×Nat)) (hL : ∀ t, t∈ps → L t.1<7 ∧ L t.2<7 ∧ (L t.1+L t.2)%7=0)
    (hInj : ∀ t∈ps, ∀ u∈ps, t≠u → V t.1*V t.2≠V u.1*V u.2)
    (j k : Nat) (hj : 0<j) (hj3 : j≤3) (hk : 0<k) (hk3 : k≤3) (hne : j≠k)
    (a b c d : A)
    (ha : sevenValues L V j ps=[a]) (hb : sevenValues L V (7-j) ps=[b])
    (hc : sevenValues L V k ps=[c]) (hd : sevenValues L V (7-k) ps=[d]) :
    a*b≠c*d := by
  have hPair (r : Nat) (hr : 0<r) (hr3 : r≤3) (x y : A)
      (hx : sevenValues L V r ps=[x]) (hy : sevenValues L V (7-r) ps=[y]) :
      ∃ t∈ps, (L t.1=r ∨ L t.2=r) ∧ x*y=V t.1*V t.2 := by
    have hxM : x∈sevenValues L V r ps := by rw [hx]; simp
    obtain ⟨t,ht,hxS⟩ := (sevenValues_mem L V r ps x).mp hxM
    obtain ⟨hl,hr',he⟩ := hL t ht
    obtain ⟨h1,h2⟩ := seven_pair_mirrored _ _ hl hr' he r hr (by omega)
    refine ⟨t,ht,?_⟩
    rcases hxS with ⟨hLx,hX⟩ | ⟨hLx,hX⟩
    · have hyM := (sevenValues_mem L V (7-r) ps (V t.2)).mpr
        ⟨t,ht,Or.inr ⟨h1.mp hLx,rfl⟩⟩
      rw [hy,List.mem_singleton] at hyM
      exact ⟨Or.inl hLx,by rw [← hX,← hyM]⟩
    · have hyM := (sevenValues_mem L V (7-r) ps (V t.1)).mpr
        ⟨t,ht,Or.inl ⟨h2.mp hLx,rfl⟩⟩
      rw [hy,List.mem_singleton] at hyM
      exact ⟨Or.inr hLx,by rw [← hX,← hyM,CommSemiring.mul_comm]⟩
  obtain ⟨t,ht,hjT,hAB⟩ := hPair j hj hj3 a b ha hb
  obtain ⟨u,hu,hkU,hCD⟩ := hPair k hk hk3 c d hc hd
  have hTU : t≠u := by
    intro he
    subst u
    have h := (hL t ht).2.2
    omega
  rw [hAB,hCD]
  exact hInj t ht u hu hTU

theorem seven_paired_values_vanish (L : Nat → Nat) (V : Nat → A)
    (ps : List (Nat×Nat)) (hlen : ps.length≤5)
    (hL : ∀ t, t∈ps → L t.1<7 ∧ L t.2<7 ∧ (L t.1+L t.2)%7=0)
    (hInj : ∀ t∈ps, ∀ u∈ps, t≠u → V t.1*V t.2≠V u.1*V u.2)
    (s : A) (hSum : ∀ j, j<7 → (sevenValues L V j ps).foldr (·+·) 0=s) :
    ∀ j, j<7 → (sevenValues L V j ps).foldr (·+·) 0=0 := by
  let B (j : Fin 7) := sevenValues L V j.val ps
  obtain ⟨hf,hm⟩ := sevenValues_fixed_and_mirrored L V ps hL
  have hM := sevenValues_mass L V ps (fun t ht =>
    ⟨(hL t ht).1,(hL t ht).2.1⟩)
  have hM1 := hm 1 (by decide) (by decide)
  have hM2 := hm 2 (by decide) (by decide)
  have hM3 := hm 3 (by decide) (by decide)
  unfold sevenMass at hM
  dsimp only at hM
  change (sevenValues L V 1 ps).length=(sevenValues L V 6 ps).length at hM1
  change (sevenValues L V 2 ps).length=(sevenValues L V 5 ps).length at hM2
  change (sevenValues L V 3 ps).length=(sevenValues L V 4 ps).length at hM3
  have hB :
      (B 0).length+2*((B (sevenLeft 0)).length+(B (sevenLeft 1)).length+
      (B (sevenLeft 2)).length)≤10 := by
    change (sevenValues L V 0 ps).length+2*((sevenValues L V 1 ps).length+
      (sevenValues L V 2 ps).length+(sevenValues L V 3 ps).length)≤10
    omega
  have hZero : s=0 := by
    refine seven_common_bucket_zero B s (fun j => hSum j.val j.isLt) hf ?_ hB ?_
    · intro j
      have hj := j.isLt
      have hj' : 0<j.val+1 := by omega
      have hj7 : j.val+1<7 := by omega
      have hEq : 7-(j.val+1)=6-j.val := by omega
      change (sevenValues L V (j.val+1) ps).length=(sevenValues L V (6-j.val) ps).length
      rw [← hEq]
      exact hm _ hj' hj7
    · intro j k hne a b c d ha hb hc hd
      have hj := j.isLt
      have hk := k.isLt
      have hD : j.val+1≠k.val+1 := fun h =>
        hne (Fin.ext (by omega))
      have hJ : 7-(j.val+1)=6-j.val := by omega
      have hK : 7-(k.val+1)=6-k.val := by omega
      exact sevenValues_products_unique L V ps hL hInj (j.val+1) (k.val+1)
        (by omega) (by omega) (by omega) (by omega) hD a b c d ha
        (by rw [hJ]; exact hb) hc (by rw [hK]; exact hd)
  intro j hj
  rw [hSum j hj,hZero]


theorem prime_seven : Prime 7 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have h := Nat.le_of_dvd (by decide : 0<7) hd
  have h0 := Nat.pos_of_dvd_of_pos hd (by decide : 0<7)
  have h2 : d≠2 := by intro e; subst d; exact (by decide : ¬2∣7) hd
  have h3 : d≠3 := by intro e; subst d; exact (by decide : ¬3∣7) hd
  have h4 : d≠4 := by intro e; subst d; exact (by decide : ¬4∣7) hd
  have h5 : d≠5 := by intro e; subst d; exact (by decide : ¬5∣7) hd
  have h6 : d≠6 := by intro e; subst d; exact (by decide : ¬6∣7) hd
  omega

theorem crtBucketExponents_nil (m n i : Nat) (terms : List Nat)
    (h : ∀ k∈terms, k%m≠i) : crtBucketExponents m n i terms=[] := by
  induction terms with
  | nil => rfl
  | cons k ks ih =>
    simp only [crtBucketExponents,ite_eq_right (h k List.mem_cons_self)]
    exact ih (fun k hk => h k (List.mem_cons_of_mem _ hk))

theorem short_prime_bucket_sums_vanish (x z : A) (p n : Nat) (hp : Prime p)
    (T : FactorTree n) (hn : 1<n) (hc : Nat.Coprime p n)
    (hx : IsExactRoot x (p*n)) (hz : IsExactRoot z n)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (terms : List Nat) (hB : ∀ k∈terms, k<p*n) (hzero : sumR terms (fun k => x^k)=0)
    (hlen : terms.length<p) :
    ∀ i, i<p → sumR (crtBucketExponents p n i terms) (fun k => z^k)=0 := by
  have h := prime_axis_bucket_sums_equal x z p n hp T hn hc hx hz hInt dom terms hB hzero
  obtain ⟨b,hb,hNo⟩ := missing_cutoff_digit p (terms.map (·%p)) (by simpa)
  have hNil := crtBucketExponents_nil p n b terms (fun k hk he => hNo
    (List.mem_map.mpr ⟨k,hk,he⟩))
  have hh := h b hb
  rw [hNil] at hh
  change 0=_ at hh
  intro i hi
  rw [h i hi,← hh]

def pairedTerms (ps : List (Nat×Nat)) : List Nat :=
  ps.flatMap (fun t => [t.1,t.2])

theorem pairedTerms_bound (N : Nat) (ps : List (Nat×Nat))
    (hB : ∀ t∈ps, t.1<N ∧ t.2<N) :
    ∀ k∈pairedTerms ps, k<N := by
  intro k hk
  obtain ⟨t,ht,hMem⟩ := List.mem_flatMap.mp hk
  have hh := hB t ht
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hMem
  exact hMem.elim (· ▸ hh.1) (· ▸ hh.2)

theorem sumR_eq_map_fold (li : List Nat) (eval : Nat → A) :
    sumR li eval = (li.map eval).foldr (·+·) 0 := by
  induction li with
  | nil => rfl
  | cons t li ih =>
    change eval t+sumR li eval=eval t+(li.map eval).foldr (·+·) 0
    rw [ih]

theorem seven_shift_eq (k s i : Nat) (hi : i<7) :
    (k+s)%7=(i+s)%7 ↔ k%7=i := by omega

theorem seven_shift_surjective (s j : Nat) (hs : s<7) (hj : j<7) :
    ∃ i, i<7 ∧ (i+s)%7=j := by
  refine ⟨(j+7-s)%7,by omega,?_⟩
  omega

theorem sevenValues_crtBucketExponents (z : A) (n s i : Nat)
    (hi : i<7) (ps : List (Nat×Nat)) :
    sevenValues (fun k => (k+s)%7) (fun k => z^(k%n)) ((i+s)%7) ps =
      (crtBucketExponents 7 n i (pairedTerms ps)).map (fun k => z^k) := by
  induction ps with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨a,b⟩ := t
    simp only [sevenValues,seven_shift_eq a s i hi,seven_shift_eq b s i hi,ih]
    change _ = (crtBucketExponents 7 n i (a::b::pairedTerms ts)).map (fun k => z^k)
    simp only [crtBucketExponents]
    by_cases ha : a%7=i <;> by_cases hb : b%7=i <;> simp [ha,hb]

theorem seven_peeling_paired (x z : A) (n s offset step : Nat)
    (T : FactorTree n) (hn : 1<n) (hs : s<7) (hc : Nat.Coprime 7 n)
    (hx : IsExactRoot x (7*n)) (hz : IsExactRoot z n) (h5 : IsExactRoot (z^step) 5)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (ps : List (Nat×Nat)) (hlen : ps.length≤5)
    (he : ∀ t∈ps, t.1<7*n ∧ t.2<7*n)
    (hL : ∀ t∈ps, ((t.1+s)%7+(t.2+s)%7)%7=0)
    (idx : (Nat×Nat) → Nat)
    (hIdx : ∀ t∈ps, idx t<5 ∧ (t.1+t.2)%n=(offset+step*(idx t))%n)
    (hInj : ∀ t∈ps, ∀ u∈ps, idx t=idx u → t=u)
    (hzero : sumR (pairedTerms ps) (fun k => x^k)=0) :
    ∀ i, i<7 → sumR (crtBucketExponents 7 n i (pairedTerms ps)) (fun k => z^k)=0 := by
  let L (k : Nat) := (k+s)%7
  let V (k : Nat) := z^(k%n)
  let terms := pairedTerms ps
  let S := sumR (crtBucketExponents 7 n 6 terms) (fun k => z^k)
  have eq := prime_axis_bucket_sums_equal x z 7 n prime_seven T hn hc hx hz hInt dom terms
    (pairedTerms_bound (7*n) ps he) hzero
  have hA : ∀ j, j<7 → (sevenValues L V j ps).foldr (·+·) 0=S := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := seven_shift_surjective s j hs hj
    change (sevenValues (fun k => (k+s)%7) (fun k => z^(k%n)) ((i+s)%7) ps).foldr (·+·) 0=S
    rw [sevenValues_crtBucketExponents z n s i hi ps,← sumR_eq_map_fold]
    exact eq i hi
  have hMir (t : Nat×Nat) (ht : t∈ps) : L t.1<7 ∧ L t.2<7 ∧ (L t.1+L t.2)%7=0 :=
    ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),hL t ht⟩
  have hProd (t : Nat×Nat) (ht : t∈ps) (u : Nat×Nat) (hu : u∈ps) (hne : t≠u) :
      V t.1*V t.2≠V u.1*V u.2 := by
    obtain ⟨hk,htZ⟩ := hIdx t ht
    obtain ⟨hl,huZ⟩ := hIdx u hu
    unfold V
    rw [← root_exponent z n t.1 hz.1,← root_exponent z n t.2 hz.1,
      ← root_exponent z n u.1 hz.1,← root_exponent z n u.2 hz.1]
    exact distinct_products_of_index z n step offset (idx t) (idx u)
      t.1 t.2 u.1 u.2 (by omega) hz.1 h5 hk hl
      (fun hh => hne (hInj t ht u hu hh)) htZ huZ
  have out := seven_paired_values_vanish L V ps hlen hMir hProd S hA
  intro i hi
  have hh := out ((i+s)%7) (Nat.mod_lt _ (by decide))
  change (sevenValues (fun k => (k+s)%7) (fun k => z^(k%n)) ((i+s)%7) ps).foldr (·+·) 0=0 at hh
  rwa [sevenValues_crtBucketExponents z n s i hi ps,← sumR_eq_map_fold] at hh


def residueTerms (m i : Nat) (terms : List Nat) : List Nat :=
  terms.filter (fun k => decide (k%m=i))

theorem coefficientsOf_residueTerms (m n i : Nat) (terms : List Nat)
    (hB : ∀ k∈terms, k<m*n) :
    coefficientsOf (residueTerms m i terms) = residuePiece m n (coefficientsOf terms) i := by
  funext k
  by_cases hk : k<m*n
  · simp only [residuePiece,hk,true_and]
    induction terms with
    | nil => by_cases h : k%m=i <;> simp [residueTerms,coefficientsOf,h]
    | cons t ts ih =>
      have ht := ih (fun j hj => hB j (List.mem_cons_of_mem _ hj))
      dsimp [residueTerms,List.filter] at *
      by_cases ht' : t%m=i <;> by_cases hk' : k%m=i
      · simp [ht',hk',coefficientsOf,add,ht]
      · have he : k≠t := by intro e; subst t; exact hk' ht'
        simp [ht',hk',coefficientsOf,add,ht,monomial,he]
      · have he : k≠t := by intro e; subst t; exact ht' hk'
        simp [ht',hk',coefficientsOf,add,ht,monomial,he]
      · simp [ht',hk',ht]
  · have hu : Upper (coefficientsOf (residueTerms m i terms)) (m*n) :=
      coefficientsOf_upper _ _ (fun j hj => hB j (List.mem_filter.mp hj).1)
    simp [residuePiece,hk,hu k (Nat.le_of_not_gt hk)]

theorem crt_bucket_zero_implies_piece_sum (x z : A) (m n i : Nat)
    (L : FactorTree m) (R : FactorTree n) (hm : 1<m) (hn : 1<n)
    (hc : Nat.Coprime m n) (hx : IsExactRoot x (m*n)) (hz : IsExactRoot z n)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (terms : List Nat) (hB : ∀ k∈terms, k<m*n) (hi : i<m)
    (hzero : sumR (crtBucketExponents m n i terms) (fun k => z^k)=0) :
    sumR (residueTerms m i terms) (fun k => x^k)=0 := by
  let f := coefficientsOf terms
  let g := residuePiece m n f i
  have hG := residuePiece_upper m n f i
  have hEval : ZeroAt x g := by
    apply zero_if_all_crt_rows x z m n L R hm hn hc hx hz hInt dom g hG
    intro t ht
    change ZeroAt z (crtRow m n hm hn hc (residuePiece m n f i) t)
    rw [crtRow_residuePiece m n hm hn hc f i t ht]
    split
    next h =>
      subst t
      unfold f
      rw [crtRow_coefficientsOf m n hm hn hc i hi terms hB]
      have hU := crtBucketExponents_bounded m n i (by omega) terms
      exact ⟨n,coefficientsOf_upper _ _ hU,by
        rw [horner_coefficientsOf _ _ _ hU,hzero]⟩
    next => exact ⟨0,fun _ _ => rfl,rfl⟩
  have h := zeroAt_bound x g (m*n) hG hEval
  change horner x (residuePiece m n (coefficientsOf terms) i) (m*n)=0 at h
  have hU (k : Nat) (hk : k∈residueTerms m i terms) : k<m*n := hB k (List.mem_filter.mp hk).1
  rwa [← coefficientsOf_residueTerms m n i terms hB,horner_coefficientsOf _ _ _ hU] at h


theorem residue_power_sum_iff_normalized (x : A) (m n i : Nat)
    (hm : 0<m) (hn : 0<n) (hi : i<m) (hX : x^(m*n)=1) (hOne : (1:A)≠0)
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (terms : List Nat) (hB : ∀ k∈terms, k<m*n) :
    sumR (residueTerms m i terms) (fun k => x^k)=0 ↔
      sumR (normalizedTerms m i terms) (fun k => (x^m)^k)=0 := by
  have hU (k : Nat) (hk : k∈residueTerms m i terms) : k<m*n := hB k (List.mem_filter.mp hk).1
  have hNorm := normalizedTerms_bounded m n i hm terms hB
  have hM := coefficientsOf_upper _ _ hU
  have hN := coefficientsOf_upper _ _ hNorm
  have zero_iff (x : A) (f : Coeff) (b : Nat) (hu : Upper f b) :
      horner x f b=0 ↔ ZeroAt x f := ⟨fun hz => ⟨b,hu,hz⟩,zeroAt_bound x f b hu⟩
  rw [← horner_coefficientsOf x _ _ hU,← horner_coefficientsOf (x^m) _ _ hNorm,
    zero_iff _ _ _ hM,zero_iff _ _ _ hN,coefficientsOf_residueTerms m n i terms hB,
    ← normalizedClass_coefficientsOf m n i hm hi terms hB]
  exact zero_iff_normalizedClass x m n hm hn _ i hi hX hOne dom

theorem seven_no_common_line_implies_normalized (x : A) (n : Nat)
    (T : FactorTree n) (hn : 1<n) (hc : Nat.Coprime 7 n) (hx : IsExactRoot x (7*n))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (terms : List Nat) (hB : ∀ k∈terms, k<7*n)
    (hzero : ∀ i, i<7 → sumR (crtBucketExponents 7 n i terms) (fun k => (x^7)^k)=0) :
    IsExactRoot (x^7) n ∧ ∀ i, i<7 → sumR (normalizedTerms 7 i terms) (fun k => (x^7)^k)=0 := by
  have hz := root_power_block x 7 n (by decide) hx
  refine ⟨hz,?_⟩
  intro i hi
  have hm : 1<7 := by decide
  have hOne : (1:A)≠0 := by simpa [Ring.intCast_one] using hInt 1 (by decide)
  have hp := crt_bucket_zero_implies_piece_sum x (x^7) 7 n i (.leaf 7 0 prime_seven) T
    hm hn hc hx hz hInt dom terms hB hi (hzero i hi)
  exact (residue_power_sum_iff_normalized x 7 n i (by decide) (by omega) hi hx.1 hOne dom terms hB).mp hp


theorem combined_low_digits (k a b : Nat) (ha : 0<a) (hb : 0<b) :
    k%(a*b)=k%a+a*((k/a)%b) := by
  let r := k%a
  let s := (k/a)%b
  let q := (k/a)/b
  have hr : r<a := Nat.mod_lt _ ha
  have hs : s<b := Nat.mod_lt _ hb
  have hK : k=r+a*s+(a*b)*q := by
    have h1 : r+a*(k/a)=k := Nat.mod_add_div k a
    have h2 : s+b*q=k/a := Nat.mod_add_div (k/a) b
    rw [← h2,Nat.mul_add,← Nat.mul_assoc,← Nat.add_assoc] at h1
    exact h1.symm
  have hBound : r+a*s<a*b := by
    have hl := Nat.mul_le_mul_left a (show s+1≤b by omega)
    rw [Nat.mul_add,Nat.mul_one] at hl
    omega
  change k%(a*b)=r+a*s
  rw [hK,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hBound]

theorem combined_low_digits_iff (k a b i j : Nat) (ha : 0<a) (hb : 0<b)
    (hi : i<a) (_hj : j<b) : k%(a*b)=i+a*j ↔ k%a=i ∧ (k/a)%b=j := by
  rw [combined_low_digits k a b ha hb]
  constructor
  · intro e
    have f := congrArg (·%a) e
    have g := congrArg (·/a) e
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_mod,Nat.mod_eq_of_lt hi] at f
    rw [Nat.add_mul_div_left _ _ ha,Nat.add_mul_div_left _ _ ha,
      Nat.div_eq_of_lt (Nat.mod_lt k ha),Nat.div_eq_of_lt hi,Nat.zero_add,Nat.zero_add] at g
    exact ⟨f,g⟩
  · rintro ⟨hl,hr⟩
    rw [hl,hr]

theorem normalizedTerms_iterated (a b i j : Nat) (ha : 0<a) (hb : 0<b)
    (hi : i<a) (hj : j<b) (terms : List Nat) :
    normalizedTerms b j (normalizedTerms a i terms) =
      normalizedTerms (a*b) (i+a*j) terms := by
  induction terms with
  | nil => rfl
  | cons k ks ih =>
    have h := combined_low_digits_iff k a b i j ha hb hi hj
    by_cases hA : k%a=i
    · by_cases hB : (k/a)%b=j
      · have hh := h.mpr ⟨hA,hB⟩
        simp only [normalizedTerms,ite_eq_left hA,ite_eq_left hB,ite_eq_left hh,ih,Nat.div_div_eq_div_mul]
      · have hh : k%(a*b)≠i+a*j := fun hh => hB (h.mp hh).2
        simp only [normalizedTerms,ite_eq_left hA,ite_eq_right hB,ite_eq_right hh,ih]
    · have hh : k%(a*b)≠i+a*j := fun hh => hA (h.mp hh).1
      simp only [normalizedTerms,ite_eq_right hA,ite_eq_right hh,ih]


def SevenPairCertificate (m : Nat) (terms : List Nat) : Prop :=
  ∃ (ps : List (Nat×Nat)) (s offset : Nat) (idx : (Nat×Nat) → Nat),
    terms=pairedTerms ps ∧ ps.length≤5 ∧ s<7 ∧
    (∀ t∈ps, ((t.1+s)%7+(t.2+s)%7)%7=0) ∧
    (∀ t∈ps, idx t<5 ∧ (t.1+t.2)%m=(offset+3*(m/5)*(idx t))%m) ∧
    (∀ t∈ps, ∀ u∈ps, idx t=idx u → t=u)

theorem pairedTerms_each_bound (N : Nat) (ps : List (Nat×Nat))
    (h : ∀ k∈pairedTerms ps, k<N) : ∀ t∈ps, t.1<N ∧ t.2<N := by
  intro t ht
  exact ⟨h _ (List.mem_flatMap.mpr ⟨t,ht,by simp⟩),
    h _ (List.mem_flatMap.mpr ⟨t,ht,by simp⟩)⟩

theorem seven_split_normalized (x : A) (m : Nat) (hm : m=10 ∨ m=30)
    (hx : IsExactRoot x (7*m))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (terms : List Nat) (hB : ∀ k∈terms, k<7*m)
    (hzero : sumR terms (fun k => x^k)=0)
    (hForm : terms.length<7 ∨ SevenPairCertificate m terms) :
    IsExactRoot (x^7) m ∧
      ∀ i, i<7 → sumR (normalizedTerms 7 i terms) (fun k => (x^7)^k)=0 := by
  have hM : 1<m := by omega
  have hc : Nat.Coprime 7 m := by rcases hm with rfl | rfl <;> decide
  obtain ⟨T⟩ := factorTree_exists m hM
  have hZ := root_power_block x 7 m (by decide) hx
  apply seven_no_common_line_implies_normalized x m T hM hc hx hInt dom terms hB
  rcases hForm with hlen | hCert
  · exact short_prime_bucket_sums_vanish x (x^7) 7 m prime_seven T hM hc hx hZ hInt dom
      terms hB hzero hlen
  · obtain ⟨ps,s,o,idx,eq,hlen,hs,hL,hIdx,hInj⟩ := hCert
    have hM5 : (m/5)*5=m := by rcases hm with rfl | rfl <;> decide
    have h5 := root_power_block (x^7) (m/5) 5 (by omega) (hM5.symm ▸ hZ)
    have h3 := coprime_power_exact ((x^7)^(m/5)) 5 3 (by decide) (by decide) (by decide) h5
    have hstep : IsExactRoot ((x^7)^(3*(m/5))) 5 := by
      rw [Nat.mul_comm 3,← pow_power]
      exact h3
    subst terms
    exact seven_peeling_paired x (x^7) m s o (3*(m/5)) T hM hs hc hx hZ hstep
      hInt dom ps hlen (pairedTerms_each_bound _ _ hB) hL idx hIdx hInj hzero

theorem seven_split_after_first_split (x : A) (q m : Nat) (hq : 0<q) (hm : m=10 ∨ m=30)
    (hx : IsExactRoot x (q*(7*m)))
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (terms : List Nat) (hB : ∀ k∈terms, k<q*(7*m))
    (hV : ∀ i, i<q → sumR (normalizedTerms q i terms) (fun k => (x^q)^k)=0)
    (hForm : ∀ i, i<q → (normalizedTerms q i terms).length<7 ∨
      SevenPairCertificate m (normalizedTerms q i terms)) :
    IsExactRoot (x^(q*7)) m ∧
      ∀ j, j<q*7 → sumR (normalizedTerms (q*7) j terms) (fun k => (x^(q*7))^k)=0 := by
  have hX := root_power_block x q (7*m) hq hx
  have hY := root_power_block (x^q) 7 m (by decide) hX
  rw [pow_power] at hY
  refine ⟨hY,?_⟩
  intro j hj
  let i := j%q
  let k := j/q
  have hi : i<q := Nat.mod_lt _ hq
  have hK : k<7 := (Nat.div_lt_iff_lt_mul hq).mpr (by simpa [Nat.mul_comm] using hj)
  have he : i+q*k=j := Nat.mod_add_div j q
  have hM := (seven_split_normalized (x^q) m hm hX hInt dom (normalizedTerms q i terms)
    (normalizedTerms_bounded _ _ _ hq _ hB) (hV i hi) (hForm i hi)).2 k hK
  rw [normalizedTerms_iterated q 7 i k hq (by decide) hi hK,he,pow_power] at hM
  exact hM


theorem quotient_phase_relation (a b q t i u : Nat) (hq : 0<q) (ht : 0<t)
    (ha : a%q=i) (hb : b%q=i)
    (h : (a+b)%(q*t)=(q*u)%(q*t)) :
    (a/q+b/q+(i+i)/q)%t=u%t := by
  have hS : a+b=(i+i)+q*(a/q+b/q) := by
    have h1 := Nat.mod_add_div a q
    have h2 := Nat.mod_add_div b q
    rw [ha] at h1
    rw [hb] at h2
    grind
  have hQ : (a+b)/q=a/q+b/q+(i+i)/q := by
    conv => lhs; rw [hS,Nat.add_mul_div_left _ _ hq,Nat.add_comm]
  have hD (k : Nat) : (k%(q*t))/q=(k/q)%t := by
    rw [combined_low_digits k q t hq ht,Nat.add_mul_div_left _ _ hq,
      Nat.div_eq_of_lt (Nat.mod_lt k hq),Nat.zero_add]
  have hE := congrArg (·/q) h
  rwa [hD,hD,hQ,Nat.mul_div_cancel_left _ hq] at hE

theorem seven_phase_certificate_pair (a b q m i k : Nat) (hq : 0<q) (hi : i<q)
    (hm : m=10 ∨ m=30) (ha : a%q=i) (hb : b%q=i)
    (h : (a+b)%(q*(7*m))=(q*(28*(m/5)*k))%(q*(7*m))) :
    let c := (i+i)/q
    let s := (4*c)%7
    let offset := m-c
    (((a/q+s)%7+(b/q+s)%7)%7=0) ∧
      (a/q+b/q)%m=(offset+3*(m/5)*k)%m := by
  have ht : 0<7*m := by omega
  have hQ := quotient_phase_relation a b q (7*m) i _ hq ht ha hb h
  let c := (i+i)/q
  have hc : c<2 := by
    unfold c
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    omega
  have hc' : c=0 ∨ c=1 := (show ∀ d : Nat, d<2 → d=0 ∨ d=1 from by intro d hd; omega) c hc
  change ((a/q+b/q+c)%(7*m))=(28*(m/5)*k)%(7*m) at hQ
  change (((a/q+(4*c)%7)%7+(b/q+(4*c)%7)%7)%7=0) ∧
      (a/q+b/q)%m=(m-c+3*(m/5)*k)%m
  rcases hm with rfl | rfl
  · change (a/q+b/q+c)%70=(56*k)%70 at hQ
    change _ ∧ (a/q+b/q)%10=(10-c+6*k)%10
    rcases hc' with he | he <;> rw [he] at hQ ⊢ <;> omega
  · change (a/q+b/q+c)%210=(168*k)%210 at hQ
    change _ ∧ (a/q+b/q)%30=(30-c+18*k)%30
    rcases hc' with he | he <;> rw [he] at hQ ⊢ <;> omega

end A401089.TreeReduction
