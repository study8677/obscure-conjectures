import AmbientRootClass
import ExceptionalAmbientRadii

namespace A238822Even.ResidueLift

open Lean.Grind A401089 RootCharacterSum PolynomialFrobenius TreeReduction FixedRootTables
attribute [local instance] Ring.intCast Semiring.natCast
variable {A : Type} [CommRing A]

private theorem rotate_cancel {M s i : Nat} (_hM : 0<M) (hs : s≤M) (hi : i<M) :
    ((i+s)%M+(M-s))%M=i := by
  rw [Nat.mod_add_mod,show i+s+(M-s)=M+i by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hi]

private theorem rotate_eq {M s i j : Nat} (hM : 0<M) (hs : s≤M) (hi : i<M) (hj : j<M) :
    (i+s)%M=j ↔ i=(j+(M-s))%M := by
  constructor
  · intro h
    rw [← h,rotate_cancel hM hs hi]
  · intro h
    rw [h,Nat.mod_add_mod,show j+(M-s)+s=M+j by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hj]

private theorem rotate_count {M s j : Nat} (hM : 0<M) (hs : s≤M) (hj : j<M)
    (xs : List Nat) (ub : ∀ i∈xs,i<M) :
    (xs.map (fun i=>(i+s)%M)).count j=xs.count ((j+(M-s))%M) := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    have hi : i<M := ub i List.mem_cons_self
    have hu : ∀ k∈rest,k<M := fun k hk=>ub k (List.mem_cons_of_mem _ hk)
    simp only [List.map_cons,List.count_cons,beq_iff_eq,ih hu,rotate_eq hM hs hi hj]

private theorem rotation_perm {M s : Nat} (hM : 0<M) (hs : s≤M)
    (xs : List Nat) (ub : ∀ i∈xs,i<M) (h : Stable M s xs) :
    (xs.map (fun i=>(i+s)%M)).Perm xs := by
  apply List.perm_iff_count.mpr
  intro j
  by_cases hj : j<M
  · rw [rotate_count hM hs hj xs ub]
    have e := h ((j+(M-s))%M) (Nat.mod_lt _ hM)
    rwa [Nat.mod_add_mod,show j+(M-s)+s=M+j by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hj] at e
  · have no1 : j∉xs := fun ht=>hj (ub j ht)
    have no2 : j∉xs.map (fun i=>(i+s)%M) := by
      intro hm
      obtain ⟨i,_,e⟩ := List.mem_map.mp hm
      exact hj (e ▸ Nat.mod_lt _ hM)
    rw [List.count_eq_zero_of_not_mem no1,List.count_eq_zero_of_not_mem no2]

theorem stable_of_rotation_perm {M s : Nat} (hM : 0<M) (hs : s≤M)
    (xs : List Nat) (ub : ∀ i∈xs,i<M)
    (h : (xs.map (fun i=>(i+s)%M)).Perm xs) : Stable M s xs := by
  intro j hj
  have H := h.count_eq ((j+s)%M)
  rw [rotate_count hM hs (Nat.mod_lt _ hM) xs ub,rotate_cancel hM hs hj] at H
  exact H

private theorem perm_sumR {xs ys : List Nat} (h : xs.Perm ys) (f : Nat → A) :
    sumR xs f=sumR ys f := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    change f a+_ = f a+_
    exact congrArg (f a+·) ih
  | swap a b l =>
    change f b + (f a+sumR l f) = f a + (f b+sumR l f)
    grind
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

private theorem sumR_rotated (M s : Nat) (x : A) (hx : x^M=1) (xs : List Nat) :
    sumR (xs.map (fun i=>(i+s)%M)) (fun i=>x^i)=sumR xs (fun i=>x^i)*x^s := by
  induction xs with
  | nil =>
    change (0:A)=0*x^s
    exact (Semiring.zero_mul _).symm
  | cons i rest ih =>
    change x^((i+s)%M)+sumR (rest.map (fun j=>(j+s)%M)) (fun j=>x^j) =
       (x^i+sumR rest (fun j=>x^j))*x^s
    rw [← root_exponent x M (i+s) hx,Semiring.pow_add,ih]
    grind

theorem stable_sum_zero {M s : Nat} (hM : 0<M) (s0 : 0<s) (sB : s<M)
    (xs : List Nat) (ub : ∀ i∈xs,i<M) (h : Stable M s xs)
    (x : A) (hx : IsExactRoot x M) (dom : ∀ a b : A,a*b=0 → a=0∨b=0) :
    sumR xs (fun i=>x^i)=0 := by
  have hp := perm_sumR (rotation_perm hM (Nat.le_of_lt sB) xs ub h) (fun i=>x^i)
  rw [sumR_rotated M s x hx.1 xs] at hp
  have H : sumR xs (fun i=>x^i)*(x^s-1)=0 := by grind
  exact (dom _ _ H).resolve_right (fun e=>hx.2 s s0 sB (by grind))

private theorem signed_scale_sum (N k a b c : Nat) (x : A) :
    sumR (signed (N*k) (a*k) (b*k) (c*k)) (fun j=>x^j) =
      sumR (signed N a b c) (fun j=>(x^k)^j) := by
  simp only [signed, sumR, List.foldr_cons, List.foldr_nil, pow_power]
  rw [Nat.mul_comm k a,Nat.mul_comm k (N-a),Nat.mul_comm k b,Nat.mul_comm k (N-b),
    Nat.mul_comm k c,Nat.mul_comm k (N-c)]
  simp only [Nat.mul_sub_right_distrib]

theorem exceptional_sum_zero {k a b c : Nat} (k0 : 0<k)
    (mem : (a,b,c)∈exceptionalRadii k)
    (x : A) (hx : IsExactRoot x (60*k))
    (hInt : ∀ z : Int, z≠0 → (z:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    sumR (signed (60*k) a b c) (fun j=>x^j)=0 := by
  let scale : Triple → Triple := fun s=>(s.1*k,s.2.1*k,s.2.2*k)
  have e : exceptionalRadii k=(exceptionalRadii 1).map scale := rfl
  rw [e] at mem
  obtain ⟨⟨u,v,w⟩,hm,he⟩ := List.mem_map.mp mem
  change (u*k,v*k,w*k)=(a,b,c) at he
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl,rfl⟩
  rw [signed_scale_sum]
  have hy : IsExactRoot (x^k) 60 :=
    root_power_block x k 60 k0 ((Nat.mul_comm 60 k) ▸ hx)
  have table (u v w : Nat) (hm : (u,v,w)∈exceptionalRadii 1) :
      ∀ j∈signed 60 u v w,j<60 := by
    intro j hj
    simp only [exceptionalRadii,permutations,List.cons_append,List.nil_append,List.mem_cons,
      List.not_mem_nil,or_false,Prod.mk.injEq,Nat.mul_one] at hm
    simp only [signed,List.mem_cons,List.not_mem_nil,or_false] at hj
    omega
  apply (packed_zero_iff_root_sum true 3 (Or.inr rfl) (x^k) hy hInt dom
    (signed 60 u v w) (by simp [signed]) (table u v w hm)).mp
  simp only [exceptionalRadii,permutations,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq,Nat.mul_one] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h <;>
    rcases h with ⟨rfl,rfl,rfl⟩ <;> decide +kernel

/-- Complete six-root concurrence classification for positive even n.
This is the root-sum theorem; the geometric catalogue count is separate. -/
theorem even_root_classification (n a b c : Nat) (hn : 0<n) (nEven : n%2=0)
    (a0 : 0<a) (aB : a<3*n) (b0 : 0<b) (bB : b<3*n) (c0 : 0<c) (cB : c<3*n)
    (x : A) (hx : IsExactRoot x (6*n))
    (hInt : ∀ z : Int, z≠0 → (z:A)≠0) (dom : ∀ a b : A, a*b=0 → a=0 ∨ b=0) :
    sumR (signed (6*n) a b c) (fun j => x^j)=0 ↔
      Stable (6*n) (3*n) (signed (6*n) a b c) ∨
      Stable (6*n) (2*n) (signed (6*n) a b c) ∨
      (∃ k, n=10*k ∧ (a,b,c)∈exceptionalRadii k) := by
  have raw := signed_exponents_bound a0 (show a<6*n by omega) b0 (show b<6*n by omega)
    c0 (show c<6*n by omega)
  constructor
  · intro h
    have cl := ambient_necessity n a b c hn a0 (by omega) b0 (by omega)
      c0 (by omega) x hx hInt dom h
    rcases cl with pairs|tri|ex
    · exact Or.inl pairs
    · exact Or.inr (Or.inl tri)
    · exact Or.inr (Or.inr (exceptional_form hn nEven aB bB cB ex))
  · rintro (pairs|tri|⟨k,e,ex⟩)
    · exact stable_sum_zero (by omega) (by omega) (by omega) _ raw pairs x hx dom
    · exact stable_sum_zero (by omega) (by omega) (by omega) _ raw tri x hx dom
    · subst n
      have eq : 6*(10*k)=60*k := by rw [← Nat.mul_assoc]
      rw [eq] at hx ⊢
      exact exceptional_sum_zero (by omega) ex x hx hInt dom

end A238822Even.ResidueLift

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
