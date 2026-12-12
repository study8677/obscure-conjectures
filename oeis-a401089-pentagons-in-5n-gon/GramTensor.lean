import CRTCharacter
import PrimitiveGram

namespace A401089.GramTensor
open Lean.Grind PrimitivePolynomial PolynomialFrobenius RootCharacterSum

def Kernel (n : Nat) (M : Nat → Nat → Int) (a : Nat → Int) (i : Nat) : Int :=
  sumR (List.range n) (fun j => M i j*a j)

def InjectiveAtZero (n : Nat) (M : Nat → Nat → Int) : Prop :=
  ∀ a : Nat → Int, (∀ i, i<n → Kernel n M a i=0) → ∀ i, i<n → a i=0

def TensorKernel (n m : Nat) (L K : Nat → Nat → Int)
    (a : Nat → Nat → Int) (i j : Nat) : Int :=
  Kernel n L (fun k => Kernel m K (a k) j) i

theorem tensor_recover (n m : Nat) (L K : Nat → Nat → Int)
    (hL : InjectiveAtZero n L) (hK : InjectiveAtZero m K)
    (a : Nat → Nat → Int)
    (h0 : ∀ i, i<n → ∀ j, j<m → TensorKernel n m L K a i j=0) :
    ∀ i, i<n → ∀ j, j<m → a i j=0 := by
  intro i hi j hj
  have h1 (l : Nat) (hl : l<m) : Kernel m K (a i) l=0 :=
    hL (fun k => Kernel m K (a k) l) (fun k hk => h0 k hk l hl) i hi
  exact hK (a i) h1 j hj

theorem explicit_tensor_kernel (n m : Nat) (L K : Nat → Nat → Int)
    (a : Nat → Nat → Int) (i j : Nat) :
    TensorKernel n m L K a i j =
      sumR (List.range n) (fun k => sumR (List.range m) (fun l => (L i k*K j l)*a k l)) := by
  unfold TensorKernel Kernel
  apply sumR_congr
  intro k _
  rw [← sumR_mul]
  apply sumR_congr
  intro l _
  exact (Int.mul_assoc ..).symm

def blockGram (low p i j : Nat) : Int := if i=j then (low:Int)*p-low else - (low:Int)

theorem sumR_of_list (l : List Nat) (f : Nat → Int) :
    sumR l f=(l.map f).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change f i+sumR l f=f i+(l.map f).sum
    rw [ih]

theorem sumR_single (n i : Nat) (c : Int) :
    sumR (List.range n) (fun j => if j=i then c else 0)= if i<n then c else 0 := by
  rw [sumR_of_list,← accum,accum_only _ _ _ List.nodup_range]
  simp only [List.mem_range]

theorem blockGram_formula (low p : Nat) (a : Nat → Int) (i : Nat) (hi : i<p-1) :
    Kernel (p-1) (blockGram low p) a i =
      (low:Int)*((p:Int)*a i-sumR (List.range (p-1)) a) := by
  unfold Kernel
  have h (j : Nat) : blockGram low p i j*a j =
      (if j=i then (low:Int)*p*a i else 0)+(- (low:Int))*a j := by
    unfold blockGram
    by_cases e : i=j
    · subst j
      simp
      grind
    · simp [e,Ne.symm e]
  rw [sumR_congr _ _ _ (fun j _ => h j),sumR_add,sumR_single,ite_eq_left hi,sumR_mul]
  grind

theorem blockGram_injective (low p : Nat) (hl : 0<low) (hp : 0<p) :
    InjectiveAtZero (p-1) (blockGram low p) := by
  intro a hz i hi
  let cs := (List.range (p-1)).map a
  have hsize : (p:Int)=(cs.length:Int)+1 := by
    simp only [cs,List.length_map,List.length_range]
    omega
  have he : cs.sum=sumR (List.range (p-1)) a := (sumR_of_list ..).symm
  have hzero (c : Int) (hc : c∈cs) : (low:Int)*((p:Int)*c-cs.sum)=0 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    rw [he,← blockGram_formula low p a j (List.mem_range.mp hj)]
    exact hz j (List.mem_range.mp hj)
  exact PrimitiveGram.recover_zero (low:Int) (p:Int) cs hsize (by omega) hzero
    (a i) (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)


def primePowerGram (low p i j : Nat) : Int :=
  if i%low=j%low then blockGram low p (i/low) (j/low) else 0

theorem digit_slice_perm (low L r : Nat) (hl : 0<low) (hr : r<low) :
    ((List.range (low*L)).filter (fun j => decide (j%low=r))).Perm
      ((List.range L).map (fun j => r+low*j)) := by
  have nodup1 : List.Nodup ((List.range (low*L)).filter (fun j => decide (j%low=r))) :=
    List.Pairwise.filter _ List.nodup_range
  have nodup2 : List.Nodup ((List.range L).map (fun j => r+low*j)) := by
    unfold List.Nodup
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    intro i j hne he
    have eq : low*i=low*j := by omega
    exact hne (Nat.mul_left_cancel hl eq)
  apply (List.perm_ext_iff_of_nodup nodup1 nodup2).mpr
  intro j
  constructor
  · intro h
    obtain ⟨hm,he⟩ := List.mem_filter.mp h
    have eq := _root_.of_decide_eq_true he
    have bound := List.mem_range.mp hm
    have lower : j/low<L := (Nat.div_lt_iff_lt_mul hl).mpr (by simpa [Nat.mul_comm] using bound)
    refine List.mem_map.mpr ⟨j/low,List.mem_range.mpr lower,?_⟩
    rw [← eq,Nat.mod_add_div]
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hbound : r+low*i<low*L := by
      have le := Nat.mul_le_mul_left low (show i+1≤L from List.mem_range.mp hi)
      rw [Nat.mul_succ] at le
      omega
    have he : (r+low*i)%low=r := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hbound,decide_eq_true he⟩

theorem gram_slice (low p r i : Nat) (hl : 0<low) (hr : r<low) (a : Nat → Int) :
    Kernel (low*(p-1)) (primePowerGram low p) a (r+low*i) =
      Kernel (p-1) (blockGram low p) (fun j => a (r+low*j)) i := by
  unfold Kernel
  have h : (r+low*i)%low=r := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  have hdiv : (r+low*i)/low=i := by rw [Nat.add_mul_div_left _ _ hl,Nat.div_eq_of_lt hr,Nat.zero_add]
  have hf (j : Nat) : primePowerGram low p (r+low*i) j*a j =
      if j%low=r then blockGram low p i (j/low)*a j else 0 := by
    unfold primePowerGram
    rw [h,hdiv]
    by_cases hEq : j%low=r
    · simp [hEq]
    · have hv : ¬r=j%low := fun h => hEq h.symm
      simp [hEq,hv]
  rw [sumR_congr _ _ _ (fun j _ => hf j)]
  have hW := A401089.CRTCharacter.sumR_filtered (List.range (low*(p-1)))
    (fun j => decide (j%low=r)) (fun j => blockGram low p i (j/low)*a j)
  simp only [decide_eq_true_eq] at hW
  rw [← hW,sumR_perm (digit_slice_perm low (p-1) r hl hr),sumR_map]
  apply sumR_congr
  intro j _
  rw [Nat.add_mul_div_left _ _ hl,Nat.div_eq_of_lt hr,Nat.zero_add]

theorem primePowerGram_injective (low p : Nat) (hl : 0<low) (hp : 0<p) :
    InjectiveAtZero (low*(p-1)) (primePowerGram low p) := by
  intro a hz i hi
  let r := i%low
  let j := i/low
  have hr := Nat.mod_lt i hl
  have hj : j<p-1 := (Nat.div_lt_iff_lt_mul hl).mpr (by simpa [Nat.mul_comm] using hi)
  have hh (k : Nat) (hk : k<p-1) :
      Kernel (p-1) (blockGram low p) (fun j => a (r+low*j)) k=0 := by
    have h1 := Nat.mul_le_mul_left low (show k+1≤p-1 by omega)
    rw [Nat.mul_succ] at h1
    have h2 : r+low*k<low*(p-1) := by change r<low at hr; omega
    rw [← gram_slice low p r k hl hr]
    exact hz _ h2
  have eq := blockGram_injective low p hl hp _ hh j hj
  have he : r+low*j=i := Nat.mod_add_div i low
  rwa [he] at eq


theorem offset_div_iff (m l i j : Nat) (hj : j≤m) (hD : l∣m) :
    l∣i+(m-j) ↔ i%l=j%l := by
  have hd : (l:Int)∣(m:Int) := Int.natCast_dvd_natCast.mpr hD
  have hEq : ((i+(m-j):Nat):Int)=(i:Int)-(j:Int)+(m:Int) := by omega
  have hc : (l:Int)∣((i+(m-j):Nat):Int) ↔ (l:Int)∣(i:Int)-(j:Int) := by
    rw [hEq]
    constructor
    · intro h
      have hh := Int.dvd_sub h hd
      have he : (i:Int)-(j:Int)+(m:Int)-(m:Int)=(i:Int)-(j:Int) := by omega
      rwa [he] at hh
    · intro h
      exact Int.dvd_add h hd
  rw [← Int.natCast_dvd_natCast,hc,Int.dvd_iff_emod_eq_zero,
    ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

section Character
variable {A : Type} [CommRing A]
attribute [local instance] Semiring.natCast Ring.intCast

theorem prime_power_gram_character (x : A) (p a i j : Nat) (hp : Prime p)
    (hx : IsExactRoot x (p^(a+1))) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (hi : i<p^(a+1)) (hj : j<p^(a+1)) :
    primitiveChar x (p^(a+1)) (j+(p^(a+1)-i))=(primePowerGram (p^a) p i j:A) := by
  let l := p^a
  let m := p^(a+1)
  have hl : 0<l := Nat.pow_pos (by have := hp.1; omega)
  have hh : m=l*p := Nat.pow_succ p a
  have hD : l∣m := ⟨p,hh⟩
  have Hd : m∣j+(m-i) ↔ j=i := by
    rw [offset_div_iff m m j i (by omega) (Nat.dvd_refl m)]
    rw [Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hi]
  have Hd' : l∣j+(m-i) ↔ j%l=i%l := offset_div_iff m l j i (by omega) hD
  rw [prime_power_character x p a _ hp hx dom]
  change (if m∣j+(m-i) then (m:A) else 0)-(if l∣j+(m-i) then (l:A) else 0) =
    (primePowerGram l p i j:A)
  unfold primePowerGram blockGram
  by_cases hij : i=j
  · subst j
    have h1 : m∣i+(m-i) := Hd.mpr rfl
    have h2 : l∣i+(m-i) := Hd'.mpr rfl
    simp only [ite_eq_left h1,ite_eq_left h2,ite_true]
    rw [hh,Semiring.natCast_mul,Ring.intCast_sub,Ring.intCast_mul,Ring.intCast_natCast,
      Ring.intCast_natCast]
  · have H : ¬m∣j+(m-i) := fun h => hij (Hd.mp h).symm
    rw [ite_eq_right H]
    by_cases hmod : i%l=j%l
    · have hd1 : l∣j+(m-i) := Hd'.mpr hmod.symm
      have hd2 : i/l≠j/l := by
        intro e
        have ei := Nat.mod_add_div i l
        have ej := Nat.mod_add_div j l
        rw [hmod,e] at ei
        exact hij (ei.symm.trans ej)
      rw [ite_eq_left hd1,ite_eq_left hmod,ite_eq_right hd2,Ring.intCast_neg,Ring.intCast_natCast]
      grind
    · have hd1 : ¬ l∣j+(m-i) := fun h => hmod (Hd'.mp h).symm
      rw [ite_eq_right hd1,ite_eq_right hmod,Ring.intCast_zero]
      grind

theorem sumR_intCast (xs : List Nat) (f : Nat → Int) :
    ((sumR xs f:Int):A)=sumR xs (fun i => (f i:A)) := by
  induction xs with
  | nil => exact Ring.intCast_zero
  | cons i xs ih =>
    change ((f i+sumR xs f : Int):A)=(f i:A)+sumR xs (fun i => (f i:A))
    rw [Ring.intCast_add,ih]

theorem retained_prime_power_independent (x : A) (p a : Nat) (hp : Prime p)
    (hx : IsExactRoot x (p^(a+1))) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0)
    (f : Coeff) (hB : Upper f (p^a*(p-1))) (hz : ZeroAt x f) :
    ∀ i, f i=0 := by
  let L := p^a
  let m := p^(a+1)
  let B := L*(p-1)
  have hp1 := hp.1
  have hL : 0<L := Nat.pow_pos (by omega)
  have hm : m=L*p := Nat.pow_succ p a
  have hB' : B<m := by
    rw [hm]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hL
  have hbig : 1<m := by
    rw [hm]
    have hh := Nat.mul_le_mul_right p (show 1≤L by omega)
    rw [Nat.one_mul] at hh
    omega
  have hK : ∀ i, i<B → Kernel B (primePowerGram L p) f i=0 := by
    intro i hi
    have hi' : i<m := Nat.lt_trans hi hB'
    have h := primitive_trace_relation x m B hbig hx.1 hInt dom f hB hz i
    rw [Nat.mod_eq_of_lt hi'] at h
    have hterm (j : Nat) (hj : j∈List.range B) :
        (f j:A)*primitiveChar x m (j+(m-i))=((primePowerGram L p i j*f j:Int):A) := by
      have hh : j<m := Nat.lt_trans (List.mem_range.mp hj) hB'
      rw [prime_power_gram_character x p a i j hp hx dom hi' hh,Ring.intCast_mul]
      grind
    rw [sumR_congr _ _ _ hterm,← sumR_intCast] at h
    have hh : ((Kernel B (primePowerGram L p) f i:Int):A)=0 := h
    apply Classical.byContradiction
    intro hz
    exact hInt _ hz hh
  intro i
  by_cases hh : i<B
  · exact primePowerGram_injective L p hL (by omega) f hK i hh
  · exact hB i (Nat.le_of_not_gt hh)


def digitGrid (l p : Nat) : List Nat :=
  (List.range l).flatMap (fun r => (List.range p).map (fun j => r+l*j))

theorem digitGrid_perm (l p : Nat) (hL : 0<l) :
    (digitGrid l p).Perm (List.range (l*p)) := by
  have mod_low (r j : Nat) (hr : r<l) : (r+l*j)%l=r := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  have div_low (r j : Nat) (hr : r<l) : (r+l*j)/l=j := by
    rw [Nat.add_mul_div_left _ _ hL,Nat.div_eq_of_lt hr,Nat.zero_add]
  have hn : (digitGrid l p).Nodup := by
    unfold digitGrid List.Nodup
    rw [List.pairwise_flatMap]
    constructor
    · intro r hr
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ List.nodup_range
      intro i j hn he
      exact hn (Nat.mul_left_cancel hL (by omega : l*i=l*j))
    · apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i j hi hj hn a ha b hb eq
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hb
      have h := congrArg (fun t => t%l) eq
      rw [mod_low _ _ (List.mem_range.mp hi),mod_low _ _ (List.mem_range.mp hj)] at h
      exact hn h
  apply (List.perm_ext_iff_of_nodup hn List.nodup_range).mpr
  intro i
  constructor
  · intro h
    obtain ⟨r,hr,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    have hh := Nat.mul_le_mul_left l (show j+1≤p from List.mem_range.mp hj)
    rw [Nat.mul_succ] at hh
    exact List.mem_range.mpr (by have := List.mem_range.mp hr; omega)
  · intro hi
    have hJ := (Nat.div_lt_iff_lt_mul hL).mpr
      (by simpa [Nat.mul_comm] using (List.mem_range.mp hi))
    exact List.mem_flatMap.mpr ⟨i%l,List.mem_range.mpr (Nat.mod_lt _ hL),
      List.mem_map.mpr ⟨i/l,List.mem_range.mpr hJ,Nat.mod_add_div i l⟩⟩

def primePowerReduce (l p : Nat) (f : Coeff) (i : Nat) : Int :=
  if i<l*(p-1) then f i-f (i%l+l*(p-1)) else 0

theorem primePowerReduce_upper (l p : Nat) (f : Coeff) :
    Upper (primePowerReduce l p f) (l*(p-1)) := by
  intro i hi
  unfold primePowerReduce
  rw [ite_eq_right (by omega)]

theorem reduction_preserves_horner (x : A) (p a : Nat) (hp : Prime p)
    (hx : IsExactRoot x (p^(a+1))) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (f : Coeff) :
    horner x f (p^(a+1)) =
      horner x (primePowerReduce (p^a) p f) (p^(a+1)) := by
  let l := p^a
  let m := p^(a+1)
  let B := l*(p-1)
  have hp1 := hp.1
  have hl : 0<l := Nat.pow_pos (by omega)
  have hm : m=l*p := Nat.pow_succ p a
  let b (i : Nat) : Int := f (i%l+B)
  have hdecomp (i : Nat) (hi : i<m) : f i=primePowerReduce l p f i+b i := by
    by_cases h : i<B
    · change f i=primePowerReduce l p f i+f (i%l+l*(p-1))
      unfold primePowerReduce
      rw [ite_eq_left h]
      omega
    · have iB : B≤i := by omega
      have hm' : m=B+l := by
        rw [hm,show p=(p-1)+1 by omega,Nat.mul_add,Nat.mul_one]
      have hi' : i< B+l := by rwa [← hm']
      have q : i/l=p-1 := by
        have low : p-1≤i/l := (Nat.le_div_iff_mul_le hl).mpr (by simpa [B,Nat.mul_comm] using iB)
        have up : i/l<p := (Nat.div_lt_iff_lt_mul hl).mpr (by simpa [hm,Nat.mul_comm] using hi)
        omega
      have heq : i=i%l+B := by
        have hh := (Nat.mod_add_div i l).symm
        rw [q] at hh
        exact hh
      rw [primePowerReduce,ite_eq_right h]
      change f i=0+f (i%l+B)
      rw [Int.zero_add]
      exact congrArg f heq
  have hz : IsExactRoot (x^l) p := root_power_block x l p hl (hm ▸ hx)
  have hseries : sumR (List.range p) (fun j => (x^l)^j)=0 :=
    geometric_root_zero _ _ hz.1 (by
      intro hg
      exact hz.2 1 (by decide) hp.1 (by rwa [Semiring.pow_one])) dom
  have lines : sumR (List.range m) (fun j => (b j:A)*x^j)=0 := by
    rw [hm,← sumR_perm (digitGrid_perm l p hl)]
    unfold digitGrid
    rw [A401089.CRTCharacter.sumR_flatMap]
    apply sumR_all_zero
    intro r hr
    have hBound := List.mem_range.mp hr
    have hterm (j : Nat) : (b (r+l*j):A)*x^(r+l*j) =
       ((f (r+B):A)*x^r)*(x^l)^j := by
      unfold b
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hBound,Semiring.pow_add,pow_power]
      grind
    rw [sumR_congr _ _ _ (fun j _ => hterm j),sumR_mul,hseries]
    grind
  rw [horner_sumR,horner_sumR]
  have hterm (j : Nat) (hj : j∈List.range m) : (f j:A)*x^j =
      ((primePowerReduce l p f j:A)*x^j)+((b j:A)*x^j) := by
    rw [hdecomp j (List.mem_range.mp hj),Ring.intCast_add]
    grind
  rw [sumR_congr _ _ _ hterm,sumR_add,lines,Semiring.add_zero]

theorem prime_power_zero_iff_reduced (x : A) (p a : Nat) (hp : Prime p)
    (hx : IsExactRoot x (p^(a+1))) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0)
    (f : Coeff) (hB : Upper f (p^(a+1))) :
    ZeroAt x f ↔ ∀ i, primePowerReduce (p^a) p f i=0 := by
  let g := primePowerReduce (p^a) p f
  have hg : Upper g (p^a*(p-1)) := primePowerReduce_upper (p^a) p f
  have hef := reduction_preserves_horner x p a hp hx dom f
  have hp1 := hp.1
  have hle : p^a*(p-1)≤p^(a+1) := by rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have hg' : Upper g (p^(a+1)) := fun i hi => hg i (Nat.le_trans hle hi)
  constructor
  · intro h
    have he := zeroAt_bound x f (p^(a+1)) hB h
    rw [hef] at he
    exact retained_prime_power_independent x p a hp hx dom hInt g hg ⟨_,hg',he⟩
  · intro h
    refine ⟨_,hB,?_⟩
    rw [hef]
    have hz : g=(fun _ => 0) := funext h
    rw [show primePowerReduce (p^a) p f=(fun _ => 0) from hz,horner_zero]


theorem truncate_sumR (f : Nat → A) (B M : Nat) (hB : B≤M)
    (hz : ∀ j, B≤j → j<M → f j=0) :
    sumR (List.range M) f=sumR (List.range B) f := by
  induction M generalizing B with
  | zero =>
    have h : B=0 := by omega
    rw [h]
  | succ M ih =>
    by_cases hb : B=M+1
    · rw [hb]
    · rw [List.range_succ,sumR_append]
      have hM := hz M (by omega) (by omega)
      have hn : sumR [M] f=0 := by apply sumR_all_zero; simpa only [List.mem_singleton] using
        (fun j (hj : j=M) => hj ▸ hM)
      rw [hn,Semiring.add_zero]
      exact ih B (by omega) (fun j h1 h2 => hz j h1 (by omega))

theorem two_prime_power_retained_independent (x : A) (p a q b : Nat)
    (hp : Prime p) (hq : Prime q) (hc : Nat.Coprime (p^(a+1)) (q^(b+1)))
    (hx : IsExactRoot x (p^(a+1)*q^(b+1)))
    (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0)
    (hInt : ∀ c : Int, c≠0 → (c:A)≠0)
    (f : Coeff) (hB : Upper f (p^(a+1)*q^(b+1)))
    (hcut : ∀ i, p^a*(p-1)≤i%(p^(a+1)) ∨ q^b*(q-1)≤i%(q^(b+1)) → f i=0)
    (hz : ZeroAt x f) :
    ∀ i, f i=0 := by
  let m := p^(a+1)
  let n := q^(b+1)
  let l := p^a
  let k := q^b
  let s := l*(p-1)
  let t := k*(q-1)
  have hp1 := hp.1
  have hq1 := hq.1
  have hl : 0<l := Nat.pow_pos (by omega)
  have hk : 0<k := Nat.pow_pos (by omega)
  have hm' : m=l*p := Nat.pow_succ p a
  have hn' : n=k*q := Nat.pow_succ q b
  have hm : 1<m := by
    rw [hm']
    have h := Nat.mul_le_mul_right p (show 1≤l by omega)
    rw [Nat.one_mul] at h; omega
  have hn : 1<n := by
    rw [hn']
    have h := Nat.mul_le_mul_right q (show 1≤k by omega)
    rw [Nat.one_mul] at h; omega
  have hs : s≤m := by rw [hm']; exact Nat.mul_le_mul_left _ (by omega)
  have ht : t≤n := by rw [hn']; exact Nat.mul_le_mul_left _ (by omega)
  let K := A401089.CRTCharacter.ordinaryMerge m n hm hn hc
  have spec (i j : Nat) (hi : i<m) (hj : j<n) : K i j<m*n ∧ K i j%m=i ∧ K i j%n=j := by
    have h := A401089.CRTCharacter.ordinaryMerge_spec m n hm hn hc i j
    simpa only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using h
  let M := primePowerGram l p
  let N := primePowerGram k q
  let F (i j : Nat) : Int := f (K i j)
  have hs0 (i j : Nat) (hi : i<m) (hj : j<n) (h : s≤i ∨ t≤j) : F i j=0 := by
    apply hcut
    have H := spec i j hi hj
    rw [H.2.1,H.2.2]
    exact h
  have hxm : IsExactRoot (x^n) m := root_power_block _ n m (by omega)
    (Nat.mul_comm m n ▸ (show IsExactRoot x (m*n) from hx))
  have hxn : IsExactRoot (x^m) n := root_power_block _ m n (by omega) hx
  have hzero (i : Nat) (hi : i<s) (j : Nat) (hj : j<t) : TensorKernel s t M N F i j=0 := by
    have hi' : i<m := by omega
    have hj' : j<n := by omega
    have hh := A401089.CRTCharacter.reindexed_primitive_trace x m n hm hn hc hx.1 hInt dom
      f hB hz i j hi' hj'
    change (sumR (List.range m) (fun u => sumR (List.range n) (fun v =>
      (F u v:A)*(primitiveChar (x^n) m (u+(m-i))*primitiveChar (x^m) n (v+(n-j))))))=0 at hh
    let T (u v : Nat) : A := ((M i u*N j v*F u v:Int):A)
    have hf : sumR (List.range m) (fun u => sumR (List.range n) (fun v =>
        (F u v:A)*(primitiveChar (x^n) m (u+(m-i))*primitiveChar (x^m) n (v+(n-j))))) =
        sumR (List.range m) (fun u => sumR (List.range n) (T u)) := by
      apply sumR_congr
      intro u hu
      apply sumR_congr
      intro v hv
      have h1 := prime_power_gram_character (x^n) p a i u hp hxm dom hi' (List.mem_range.mp hu)
      have h2 := prime_power_gram_character (x^m) q b j v hq hxn dom hj' (List.mem_range.mp hv)
      rw [h1,h2]
      unfold T
      simp only [Ring.intCast_mul]
      grind
    rw [hf] at hh
    have outer : sumR (List.range m) (fun u => sumR (List.range n) (T u)) =
      sumR (List.range s) (fun u => sumR (List.range n) (T u)) := by
      apply truncate_sumR _ _ _ hs
      intro u hu hU
      apply sumR_all_zero
      intro v hv
      unfold T
      rw [hs0 u v hU (List.mem_range.mp hv) (Or.inl hu),Int.mul_zero,Ring.intCast_zero]
    have inner : sumR (List.range s) (fun u => sumR (List.range n) (T u)) =
      sumR (List.range s) (fun u => sumR (List.range t) (T u)) := by
      apply sumR_congr
      intro u hu
      apply truncate_sumR _ _ _ ht
      intro v hv hV
      unfold T
      rw [hs0 u v (by have := List.mem_range.mp hu; omega) hV (Or.inr hv),Int.mul_zero,Ring.intCast_zero]
    rw [outer,inner] at hh
    have cast : ((TensorKernel s t M N F i j:Int):A)=0 := by
      rw [explicit_tensor_kernel,sumR_intCast]
      have hh' : sumR (List.range s) (fun u => ((sumR (List.range t)
          (fun v => M i u*N j v*F u v):Int):A)) =
          sumR (List.range s) (fun u => sumR (List.range t) (T u)) := by
        apply sumR_congr
        intro u _
        rw [sumR_intCast]
      exact hh'.trans hh
    apply Classical.byContradiction
    intro h
    exact hInt _ h cast
  have hrec := tensor_recover s t M N (primePowerGram_injective l p hl (by omega))
    (primePowerGram_injective k q hk (by omega)) F hzero
  intro i
  by_cases hi : i<m*n
  · by_cases hcut' : s≤i%m ∨ t≤i%n
    · exact hcut i hcut'
    · have il : i%m<s := by omega
      have ir : i%n<t := by omega
      have ei := spec (i%m) (i%n) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      have jj := A401089.CRTCharacter.residue_pair_unique m n _ i hm hn hc ei.1 hi ei.2.1 ei.2.2
      have zz := hrec _ il _ ir
      change f (K (i%m) (i%n))=0 at zz
      rwa [jj] at zz
  · exact hB i (Nat.le_of_not_gt hi)
end Character
end A401089.GramTensor
