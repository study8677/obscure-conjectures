import ScaledRootLink

namespace EquilateralChord.BlockDecomposition
open Lean.Grind A401089
open PrimitivePolynomial PolynomialFrobenius RootCharacterSum CRTCharacter GramTensor GenericGram TreeReduction
open SixRootSplit
attribute [local instance] Semiring.natCast Ring.intCast
variable {A : Type} [CommRing A]

theorem sum_factor_left (x : A) (p : List Nat) (f : Nat→A) :
    sumR p (fun i=>x*f i)=x*sumR p f := by
  induction p with
  | nil => change (0:A)=x*0; grind
  | cons a p ih => change x*f a+sumR p _=x*(f a+sumR p f); rw [ih]; grind

theorem slice_sum (x : A) (terms : List Nat) (q t : Nat) :
    sumR (terms.filter (fun r=>r%q==t)) (fun j=>x^j) =
      x^t*sumR (normalizedTerms q t terms) (fun i=>(x^q)^i) := by
  induction terms with
  | nil =>
    change (0:A)=x^t*0
    grind
  | cons j terms ih =>
    by_cases e : j%q=t
    · rw [List.filter_cons,normalizedTerms]
      simp only [beq_iff_eq,e,ite_true]
      change x^j+sumR (terms.filter _) _ = x^t*((x^q)^(j/q)+sumR (normalizedTerms q t terms) _)
      rw [ih]
      have p : x^j=x^t*((x^q)^(j/q)) := by
        have ee : t+q*(j/q)=j := by rw [←e,Nat.mod_add_div]
        rw [pow_power,←Semiring.pow_add,ee]
      rw [p]
      grind
    · rw [List.filter_cons,normalizedTerms]
      simp [e,ih]

theorem root_pow_nonzero (x : A) (m j : Nat) (hm : 0<m) (hx : IsExactRoot x m)
    (hOne : (1:A)≠0) (dom : ∀ a b : A,a*b=0→a=0∨b=0) :
    x^j≠0 := by
  have nx : x≠0 := by
    intro h
    have e : x^m=0 := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
      rw [Semiring.pow_succ,h]
      grind
    exact hOne (hx.1.symm.trans e)
  induction j with
  | zero => simpa [Semiring.pow_zero] using hOne
  | succ j ih =>
    intro h
    rw [Semiring.pow_succ] at h
    rcases dom _ _ h with ha|hb
    · exact ih ha
    · exact nx hb


theorem split_filter_lengths {α : Type} (l : List α) (p : α→Bool) :
    (l.filter p).length+(l.filter (fun x=>!(p x))).length=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases e : p a <;> simp [e] <;> omega

theorem zero_list_not_one (x : A) (N : Nat) (hN : 0<N) (hroot : IsExactRoot x N)
    (hOne : (1:A)≠0) (dom : ∀ a b : A,a*b=0→a=0∨b=0)
    (l : List Nat) (h : sumR l (fun a=>x^a)=0) :
    l.length≠1 := by
  intro e
  cases l with
  | nil => simp at e
  | cons a l =>
    have el : l=[] := by have h : (a::l).length=l.length+1 := rfl; exact List.length_eq_zero_iff.mp (by omega)
    subst l
    change x^a+0=0 at h
    have e := root_pow_nonzero x N a hN hroot hOne dom
    apply e
    grind

theorem filter_perm_split {α : Type} (l : List α) (p : α→Bool) :
    l.Perm (l.filter p++l.filter (fun x=>!(p x))) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases e : p x with
    | true =>
      simpa [e] using ih.cons x
    | false =>
      have h : (l.filter p++x::l.filter (fun x=>!(p x))).Perm
          (x::(l.filter p++l.filter (fun x=>!(p x)))) := List.perm_middle
      simpa [e] using (ih.cons x).trans h.symm

theorem split_modular_six (x : A) (n : Nat) (hn : 0<n) (hx : IsExactRoot x (6*n))
    (hInt : ∀ c : Int,c≠0 → (c:A)≠0) (dom : ∀ a b : A,a*b=0→a=0∨b=0)
    (terms : List Nat) (hlen : terms.length=6) (hB : ∀ j∈terms,j<6*n)
    (hzero : sumR terms (fun j=>x^j)=0) :
    let q := n/(n.gcd 5)
    (∃ t, ∀ i∈terms,i%q=t) ∨
    ∃ l r, terms.Perm (l++r) ∧ sumR l (fun i=>x^i)=0 ∧ sumR r (fun i=>x^i)=0 ∧
      (l.length=2 ∨ r.length=2 ∨ l.length=3 ∧ r.length=3) := by
  intro q
  have eq : q=n/(n.gcd 5) := rfl
  have qpos : 0<q := by
    rw [eq]
    exact Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n 5)) (Nat.gcd_pos_of_pos_left _ hn)
  obtain ⟨_,H⟩ := six_powers_split_normalized_sums x n hn hx hInt dom terms (by omega) hB hzero
  have hOne : (1:A)≠0 := by simpa [Ring.intCast_one] using hInt 1 (by decide)
  by_cases e : ∃ t, ∀ i∈terms,i%q=t
  · exact Or.inl e
  · obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil terms (by intro z; rw [z] at hlen; contradiction)
    let t := a%q
    let p := fun i : Nat=>i%q==t
    let l := terms.filter p
    let r := terms.filter (fun i=>!(p i))
    have hall : terms.Perm (l++r) := filter_perm_split terms p
    have hl : sumR l (fun j=>x^j)=0 := by
      change sumR (terms.filter (fun b=>b%q==t)) _=0
      rw [slice_sum x terms q t,H t (Nat.mod_lt a qpos)]
      grind
    have hr : sumR r (fun j=>x^j)=0 := by
      have E := sumR_filter_split terms (fun j=>x^j) p
      change sumR terms _=sumR l _+sumR r _ at E
      rw [hzero,hl] at E
      grind
    have haL : a∈l := List.mem_filter.mpr ⟨ha,by simp [p,t]⟩
    have hnL : l≠[] := by intro z; rw [z] at haL; simp at haL
    have hnR : r≠[] := by
      intro z
      apply e
      refine ⟨t,?_⟩
      intro j hj
      by_cases he : j%q=t
      · exact he
      · have hm : j∈r := List.mem_filter.mpr ⟨hj,by simp [p,he]⟩
        rw [z] at hm
        simp at hm
    have L := List.length_pos_iff.mpr hnL
    have R := List.length_pos_iff.mpr hnR
    have eLen := split_filter_lengths terms p
    change l.length+r.length=terms.length at eLen
    have l1 := zero_list_not_one x (6*n) (by omega) hx hOne dom l hl
    have r1 := zero_list_not_one x (6*n) (by omega) hx hOne dom r hr
    exact Or.inr ⟨l,r,hall,hl,hr,by omega⟩

end EquilateralChord.BlockDecomposition
